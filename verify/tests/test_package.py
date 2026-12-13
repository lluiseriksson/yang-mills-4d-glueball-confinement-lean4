import pytest

import check_package as package
from project import PINS, VER, closure


@pytest.mark.parametrize('bad', ['axiom bad : False', 'by sorry', 'by admit', 'sorryAx',
                                 'by native_decide', 'set_option debug.skipKernelTC true'])
def test_supplementary_scan(bad):
    with pytest.raises(ValueError, match='proof escape'):
        package.scan('/- note /- nested -/ -/ '+bad, 'fixture')


def test_comments_and_strings():
    package.scan('def x := "sorry" -- admit\n/- axiom /- sorry -/ -/\ntheorem t : True := trivial',
                 'fixture')
    with pytest.raises(ValueError, match='unclosed'):
        package.lean_code('/- unclosed')


@pytest.mark.parametrize('change', ['new', 'absent', 'tampered', 'duplicate', 'symlink'])
def test_manifest_rejects(tmp_path, change):
    pdf = tmp_path/'paper.pdf'
    pdf.write_bytes(b'original')
    sums = tmp_path/'SHA256SUMS'
    sums.write_text(package.manifest(tmp_path))
    package.check_manifest(tmp_path)
    if change == 'tampered':
        pdf.write_bytes(b'altered')
    if change == 'new':
        (tmp_path/'extra').write_text('new')
    if change == 'absent':
        pdf.unlink()
    if change == 'duplicate':
        sums.write_text(sums.read_text()*2)
    if change == 'symlink':
        (tmp_path/'extra').symlink_to(pdf)
    with pytest.raises(ValueError):
        package.check_manifest(tmp_path)


@pytest.mark.parametrize('diagnostic', ['Overfull', 'Underfull', 'LaTeX Warning', 'Missing character'])
def test_log_check(diagnostic):
    with pytest.raises(ValueError, match='TeX diagnostics'):
        package.check_pdf_log(diagnostic+'\nOutput written on main.pdf (19 pages, 42 bytes).', 42)


def test_axiom_change():
    report = package.read(VER/'endpoints/R13.txt')
    names = package.query('R13','endpoints','#print axioms ',1)
    package.check_axioms(report, names)
    for altered in ('', report*2, report.replace('propext','unverified'),
                    report.replace('glueball_spectrum','other')):
        with pytest.raises(ValueError):
            package.check_axioms(altered, names)


def test_optional_oracle_dependencies():
    line = "'T' depends on axioms: [Quot.sound, propext]"
    package.check_axioms(line, ['T'], allow_subset=True)
    with pytest.raises(ValueError):
        package.check_axioms(line, ['T'])
    with pytest.raises(ValueError):
        package.check_axioms(line.replace('propext', 'unverified'), ['T'], allow_subset=True)


def test_missing_import_and_cycle():
    with pytest.raises(ValueError, match='unknown import'):
        closure('R11',lambda _: 'import Extraneous.File')
    with pytest.raises(ValueError, match='cyclic import'):
        closure('R11',lambda _: 'import YangMills.OS.WilsonConfinement')


def test_real_closures():
    assert [len(closure(t)) for t in PINS] == [208, 219, 229]
    last = closure('R13')
    for module in ('WilsonGlueballOS', 'WilsonGlueballEdge', 'OSVectorLaplace'):
        assert 'YangMills.OS.'+module in last


def test_paper_concordance():
    entries = package.paper()
    signatures = {tag: package.THEOREM.findall(package.read(VER/'signatures'/f'{tag}.txt'))
                  for tag in PINS}
    package.concordance(entries, signatures)
