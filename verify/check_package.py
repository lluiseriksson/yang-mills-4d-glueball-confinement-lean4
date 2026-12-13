#!/usr/bin/env python3
"""Check review evidence offline. --sources reads Git objects, --pdf rebuilds in scratch."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from project import (EXTRA, MATHLIB, PINS, ROOT, VER, check, check_sources,
                     closure, imports, project, roots)
from verify_zero_float import audit

INPUTS = {'job.log', 'prompt_astra_glueball_paper.md'}
GENERATED = {'.git', '__pycache__', '.pytest_cache', '.lake'}
AXIOMS = '[propext, Classical.choice, Quot.sound]'
ERROR = re.compile(r'Warning|Overfull|Underfull|Missing character|^!|Error:|undefined references', re.M)
NAME = r'YangMills\.\w+(?:\.\w+)*'
THEOREM = re.compile(r'^(' + NAME + r')(?=[ .{:]|$)', re.M)
DEFINITION = re.compile(r'^(?:@\[.*?\] )?(?:def|structure|inductive|opaque) (' + NAME + ')', re.M)
TOP = {'README.md', 'READY_FOR_GEMINI_REVIEW.md', 'STATEMENT_CONCORDANCE.md',
       'Makefile', 'pytest.ini', 'paper/main.tex', 'paper/main.pdf', 'paper/main.log',
       'verify/build.py', 'verify/replay.py', 'verify/check_package.py', 'verify/project.py',
       'verify/kernel/Replay.lean', 'verify/kernel/Compare.lean', 'verify/kernel/LICENSE',
       'verify/Joint.lean', 'verify/Joint.txt',
       'verify/verify_zero_float.py', 'verify/revisions.tsv', 'verify/theorems.tsv',
       'verify/tests/test_exact.py', 'verify/tests/test_package.py'}


def read(path):
    return path.read_text(encoding='utf-8')


def artifacts(base=ROOT):
    files = []
    for path in base.rglob('*'):
        rel = path.relative_to(base)
        if GENERATED.intersection(rel.parts):
            continue
        if base == ROOT and str(rel) in INPUTS | {'SHA256SUMS'}:
            continue
        if base != ROOT and str(rel) == 'SHA256SUMS':
            continue
        check(not path.is_symlink(), f'symlink {rel}')
        if path.is_file():
            check(not set(str(rel)) & {'\n', '\r', '\\'}, f'invalid filename {rel}')
            files.append(str(rel))
    return sorted(files)


def manifest(base=ROOT):
    return ''.join(f'{sha256((base/f).read_bytes()).hexdigest()}  {f}\n' for f in artifacts(base))


def check_manifest(base=ROOT):
    target = base/'SHA256SUMS'
    check(not target.is_symlink() and target.read_bytes() == manifest(base).encode(),
          'SHA256SUMS mismatch, missing file, or unlisted artifact')


def lean_code(s):
    """Remove nested comments and strings for the supplementary source scan."""
    pieces, start, depth = [], 0, 0
    tokens = re.compile(r'/-|-/|--|"')
    while (m := tokens.search(s, start)):
        if not depth:
            pieces.append(s[start:m.start()])
        start = m.end()
        if m[0] == '/-':
            depth += 1
        elif m[0] == '-/':
            check(depth > 0, 'unmatched closing comment')
            depth -= 1
        elif not depth and m[0] == '--':
            start = s.find('\n', start)
            if start == -1:
                return ' '.join(pieces)
        elif not depth:
            end = re.compile(r'(?:\\.|[^"\\])*"').match(s, start)
            check(end, 'unterminated string')
            start = end.end()
    check(not depth, 'unclosed comment')
    return ' '.join([*pieces, s[start:]])


def scan(s, where):
    forbidden = re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|skipKernelTC)\b', lean_code(s))
    check(not forbidden, f'proof escape in {where}: {forbidden}')


def check_pdf_log(log, size):
    check(not ERROR.search(log), 'TeX diagnostics')
    check(f'Output written on main.pdf (19 pages, {size} bytes).' in log, 'TeX summary')


def rebuild_pdf():
    with tempfile.TemporaryDirectory() as work:
        target = Path(work)
        shutil.copyfile(ROOT/'paper/main.tex', target/'main.tex')
        for _ in range(3):
            run = subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error',
                                  '-interaction=nonstopmode','main.tex'], cwd=target,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            check(run.returncode == 0, run.stdout[-1800:].decode(errors='replace'))
        pdf = (target/'main.pdf').read_bytes()
        check_pdf_log(read(target/'main.log'), len(pdf))
        check(pdf == (ROOT/'paper/main.pdf').read_bytes(), 'PDF bytes differ (check TeX environment)')
    print('Clean three-pass pdfLaTeX build matched paper/main.pdf byte for byte')


def paper():
    p = ROOT/'paper'
    tex = read(p/'main.tex')
    check_pdf_log(read(p/'main.log'), (p/'main.pdf').stat().st_size)
    abstract = tex.split(r'\begin{abstract}')[1].split(r'\end{abstract}')[0]
    title = re.search(r'\\newcommand\{\\papertitle\}\{([^}]+)\}', tex)[1]
    check(not re.search(r'—|---|\\textemdash', title+abstract), 'title/abstract dash')
    keys = re.findall(r'\\bibitem\{(.*?)\}', tex)
    refs = {k for group in re.findall(r'\\cite\{(.*?)\}', tex) for k in group.split(',')}
    check(set(keys) == refs and len(keys) == 11, 'bibliography coverage')
    for s in ('ARR-2026-1J66B9WCZJ9CHVJS', '10.1103/PhysRevD.10.2445',
              '10.1016/0003-4916(78)90039-8', '10.1007/3-540-11559-5',
              '10.1016/0550-3213(83)90609-0', MATHLIB):
        check(s in tex, s)
    pdf = subprocess.check_output(['pdftotext','-layout', p/'main.pdf','-']).decode()
    flat = ' '.join(pdf.split())
    check(title in flat and 'ARR-2026-1J66B9WCZJ9CHVJS' in flat, 'PDF title / predecessor')
    check(pdf.count('\f') == 19 and '??' not in pdf and '�' not in pdf, 'PDF extraction')
    check(not re.search(r'[\x00-\x08\x0b\x0e-\x1f]', pdf), 'invalid PDF text controls')
    entries = re.findall(r'\\thm\{(\w+)\}\{([^}]+)\}', tex)
    check(len(entries) == len(set(t[0] for t in entries)) == 18, 'theorem count')
    for i, (_, name) in enumerate(entries, 1):
        check(f'Theorem {i} {name}.' in flat, f'PDF theorem {i} {name}')
    for item in ('Weak coupling', 'lattice spacing is fixed', 'Clay Yang', 'no spatial',
                 'continuous spectral edge', 'no optimality', 'interior sign'):
        check(item.lower() in flat.lower(), f'scope {item}')
    return entries


def query(tag, kind, cmd, count):
    src = read(VER/kind/f'{tag}.lean')
    check(src.startswith(imports(tag)), 'imports in '+kind)
    body = src[len(imports(tag)):].splitlines()
    names = [s[len(cmd):] for s in body if s.startswith(cmd)]
    check(len(names) == len(set(names)) == count, f'{kind} count {tag}')
    check(all(re.fullmatch(NAME, name) for name in names), f'{kind} syntax')
    check(all(s.startswith(cmd) or (kind == 'oracles' and s.startswith('-- ')) for s in body),
          f'unexpected command in {kind}')
    return names


def check_axioms(output, names, allow_subset=False):
    rows = [s for s in output.splitlines() if 'depends on axioms' in s or
            'does not depend on any axioms' in s]
    check(len(rows) == len(names), 'axiom readout length')
    for row, name in zip(rows, names):
        prefix = f"'{name}' depends on axioms: "
        if allow_subset:
            if row == f"'{name}' does not depend on any axioms":
                continue
            check(row.startswith(prefix+'[') and row.endswith(']'), 'axiom readout shape')
            used = row[len(prefix)+1:-1].split(', ')
            check(len(set(used)) == len(used) and set(used) <= set(AXIOMS[1:-1].split(', ')),
                  'unexpected dependency')
        else:
            check(row == prefix + AXIOMS, 'axiom readout mismatch')
    check(not re.search('error:|warning:|sorryAx', output), 'Lean diagnostic')


def kernel(tag, modules, count):
    expected = {'R11': (28,), 'R12': (21,), 'R13': (14, 5, 4)}
    checked = read(VER/'kernel'/f'{tag}.entries').splitlines()
    check(checked == [f'{m} matched imports and {n} declarations'
                      for m, n in zip(roots(tag), expected[tag], strict=True)],
          'entry module comparison')
    lines = read(VER/'kernel'/f'{tag}.txt').splitlines()
    check(lines[0] == 'Lean 4.29.0-rc6 ['+', '.join(roots(tag))+']', 'kernel roots')
    n = re.fullmatch(r'(\d+) required theorems, (\d+) modules, (\d+) declaration entries', lines[1])
    check(n and int(n[1]) == count and int(n[2]) == len(modules), 'traversal count')
    check(lines[2] == 'axioms: '+AXIOMS[1:-1], 'aggregate dependencies')
    report = re.fullmatch(r'kernel replay: (\d+) distinct constants, (\d+) unsafe/partial skipped', lines[3])
    check(report and int(n[3]) >= int(report[1]) > count, 'missing replay')
    check(lines[4:4+len(modules)] == ['module '+m for m in sorted(modules)], 'actual Lean closure')
    skips = [s for s in lines[4:] if s.startswith('skip ')]
    used = [s for s in lines[4:] if s.startswith('type constant YangMills.')]
    check(len(skips) == int(report[2]) and len(used) > 10, 'kernel details')
    check(lines[4+len(modules):] == skips + used, 'trailing kernel output')
    return report[1], report[2]


def verify_tree(tag, counts, index):
    m, s, d, q = counts
    tree = project(tag)
    modules = closure(tag)
    check(len(modules) == m, 'import count')
    expected = set(map(str, modules.values())) | set(EXTRA)
    check(set(artifacts(tree)) == expected, 'closure file set '+tag)
    check(read(tree/'lean-toolchain').strip() == 'leanprover/lean4:v4.29.0-rc6', 'toolchain')
    pins = json.loads(read(tree/'lake-manifest.json'))['packages']
    check([k['rev'] for k in pins if k['name'] == 'mathlib'] == [MATHLIB]
          and MATHLIB in read(tree/'lakefile.lean'), 'Mathlib pin')
    check('GNU AFFERO GENERAL PUBLIC LICENSE' in read(tree/'LICENSE'), 'source license')
    sources = {}
    for path in modules.values():
        src = read(tree/path)
        scan(src, path)
        sources[str(path)] = src.splitlines()
    names = query(tag,'signatures','#check ',s)
    defs = query(tag,'definitions','#print ',d)
    oracle = query(tag,'oracles','#print axioms ',q)
    endpoint = query(tag,'endpoints','#print axioms ',1)
    check(set(endpoint) <= set(oracle) <= set(names), 'focal declarations')
    output = read(VER/'signatures'/f'{tag}.txt')
    bodies = read(VER/'definitions'/f'{tag}.txt')
    check(not re.search('error:|warning:|sorryAx',output+bodies), 'Lean diagnostic')
    check(THEOREM.findall(output) == names, f'signatures {tag}')
    check(DEFINITION.findall(bodies) == defs, f'definitions {tag}')
    check_axioms(read(VER/'endpoints'/f'{tag}.txt'), endpoint)
    rows = [r for r in index if r[0] == tag]
    check([r[1] for r in rows] == names, 'index coverage')
    printed = output.splitlines()
    for _, name, path, line, first in rows:
        check(int(line) >= 1 and int(first) >= 1, 'positive locations')
        src = sources[path][int(line)-1]
        match = re.search(r'\b(?:theorem|lemma)\s+([\w.]+)', src)
        check(match and name.endswith('.'+match[1]) and
              THEOREM.match(printed[int(first)-1])[1] == name, f'index {tag} {name}')
    distinct, skipped = kernel(tag,modules,s)
    print(f'{tag} OK   {m} modules, {s} types, {d} definitions, '
          f'{distinct} kernel constants ({skipped} unsafe/partial skipped)')
    return names


def concordance(entries, names):
    text = read(ROOT/'STATEMENT_CONCORDANCE.md')
    rows = re.findall(r'^\| (\d+) \| ([^|]+) \| (R1[123]) \| \x60([^\x60]+)\x60 \|', text, re.M)
    check(len(rows) == len(entries), 'concordance coverage')
    for number, (row, (_, label)) in enumerate(zip(rows,entries),1):
        i, title, tag, symbol = row
        check((i,title) == (str(number),label) and
              sum(n.endswith('.'+symbol) for n in names[tag]) == 1, f'concordance {i}')
    ready = read(ROOT/'READY_FOR_GEMINI_REVIEW.md')
    check(all(word in ready for word in ('#1395', 'Published release v1.0.0', 'Gemini', 'Opus')), 'review status')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources', action='store_true')
    parser.add_argument('--pdf', action='store_true')
    opts = parser.parse_args()
    check_manifest()
    check(TOP <= set(artifacts()), 'missing package components')
    entries = paper()
    names = {}
    rows = [s.split('\t') for s in read(VER/'revisions.tsv').splitlines()]
    index = [s.split('\t') for s in read(VER/'theorems.tsv').splitlines()]
    check([r[0] for r in rows] == list(PINS), 'revision order')
    check(len(index) == 218 and all(len(r) == 5 for r in index), 'index shape')
    for tag, commit, _, entries_csv, *counts in rows:
        check(commit == PINS[tag] and entries_csv.split(',') == roots(tag), 'revision mismatch')
        names[tag] = verify_tree(tag, list(map(int, counts)), index)
    scan(read(VER/'Joint.lean'), 'Joint')
    check_axioms(read(VER/'Joint.txt'), ['Review.commonLaw','Review.threeColors'])
    concordance(entries, names)
    check(audit(read(VER/'verify_zero_float.py')) == (0, 0, 0), 'exact verifier')
    if opts.sources:
        check_sources()
    if opts.pdf:
        rebuild_pdf()
    print(f'PASS  {len(artifacts())} files, {len(entries)} numbered results, complete SHA256SUMS')


if __name__ == '__main__':
    main()

