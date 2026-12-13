"""Pinned proof roots, source dependency traversal and Git correspondence."""
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
VER = ROOT / 'verify'
REPO = Path(os.environ.get('SPINE_REPO', ROOT.parent / 'eriksson-prog-spine' /
                           'spine-m3-r13-glueball-spectrum')).resolve()
PINS = {
    'R11': '5e946e80f28fb5cc95c38332e1d2714cfb58b8ae',
    'R12': '6e3cac8a087bd2891abdb0b0fb7d808ce1246220',
    'R13': '8973ed033015c4b0211203d773fe1f71bee262e1',
}
ENTRIES = {
    'R11': ('WilsonConfinement',),
    'R12': ('WilsonTemporalTransfer',),
    'R13': ('WilsonGlueballOS', 'WilsonGlueballEdge', 'OSVectorLaplace'),
}
MATHLIB = '07642720480157414db592fa85b626dafb71355b'
EXTRA = ('lean-toolchain', 'lakefile.lean', 'lake-manifest.json', 'LICENSE')
HEADS = ('Connected plaquettes and', 'Temporal reflection and the rectangular',
         'Static potential and asymptotic', 'Rectangular Wilson-loop area law')


def check(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(['git', '-C', REPO, *args],
                                   env=dict(os.environ, GIT_OPTIONAL_LOCKS='0'))


def roots(tag):
    return ['YangMills.OS.' + name for name in ENTRIES[tag]]


def imports(tag):
    return ''.join(f'import {name}\n' for name in roots(tag))


def project(tag):
    return ROOT / 'lean' / tag


def dependencies(source):
    for dep in re.findall(r'^[ \t]*(?:public +)?import +(?:all +)?([\w.]+)', source, re.M):
        if dep.startswith('YangMills.'):
            yield dep
        else:
            check(dep.split('.')[0] in {'Mathlib','Lean','Std','Init','Batteries','Qq','Aesop'},
                  f'unknown import {dep}')


def closure(tag, read=None):
    """Topological order. Independently checked against Lean's loaded module list."""
    result = {}
    seen = set()

    def visit(name):
        if name in result:
            return
        check(name not in seen, f'cyclic import {name}')
        seen.add(name)
        path = Path(name.replace('.', '/') + '.lean')
        source = read(path) if read else (project(tag) / path).read_text(encoding='utf-8')
        for dep in dependencies(source):
            visit(dep)
        result[name] = path

    for name in roots(tag):
        visit(name)
    return result


def oracle(tag):
    source = git('show', PINS[tag]+':oracle_check.lean').decode()
    i = 13 - int(tag[1:])
    start = source.index('-- ' + HEADS[i])
    end = source.index('-- ' + HEADS[i+1], start)
    return imports(tag) + source[start:end].rstrip() + '\n'


def check_sources():
    previous = '654580a0da71e4f3247baea4caaa6422915f0113'
    for tag, commit in PINS.items():
        check(git('rev-parse', commit+'^').decode().strip() == previous, 'ancestry')
        previous = commit
        objects = {}
        for record in git('ls-tree', '-rz', commit, '--', 'YangMills', *EXTRA).split(b'\0'):
            if record:
                info, key = record.split(b'\t', 1)
                objects[key.decode()] = info.split()[-1].decode()
        files = set(map(str, closure(tag).values())) | set(EXTRA)
        for path in files:
            data = (project(tag)/path).read_bytes()
            digest = hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
            check(objects[path] == digest, f'Git mismatch {tag}/{path}')
        changed = git('diff','--name-only',commit+'^',commit,'--','YangMills').decode().splitlines()
        check(set(changed) <= files, f'missing changes {set(changed)-files}')
        check(oracle(tag) == (VER/'oracles'/f'{tag}.lean').read_text(), 'oracle mismatch')
        print(f'{tag} Git match for {len(files)} blobs, {len(changed)} changed modules and focal oracle')
