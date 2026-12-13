#!/usr/bin/env python3
"""Compare live Lean output with the archive. All new objects go to temporary space."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from build import build, environment
from check_package import check_axioms, check_manifest, query, read
from project import MATHLIB, REPO, ROOT, VER, check, check_sources, project, roots

os.environ['GIT_OPTIONAL_LOCKS'] = '0'


def live(tag, env, *args):
    print(tag, 'lean', *[str(x).replace(str(ROOT)+'/', '') for x in args], flush=True)
    proc = subprocess.run(['lean', *args], env=env, cwd=project(tag),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(proc.returncode == 0, proc.stdout.decode(errors='replace')[-2500:])
    return proc.stdout


def compare(actual, path):
    check(actual == path.read_bytes(), f'different Lean output for {path.name}')


def compare_entries(tag, env, objects, dest, rebuild=True):
    results = []
    for mod in roots(tag):
        source = Path(mod.replace('.', '/') + '.lean')
        obj = source.with_suffix('.olean')
        fresh = dest/obj
        if rebuild:
            fresh.parent.mkdir(parents=True, exist_ok=True)
            diagnostics = live(tag, env, '-o', fresh, source)
            check(not diagnostics, diagnostics.decode(errors='replace')[-2500:])
        results.append(live(tag, env, '--run', VER/'kernel/Compare.lean',
                            mod, fresh, objects/obj))
    return b''.join(results)


def run(tag, env, mode, n):
    version = live(tag, env, '--version')
    check(b'00659f8e6071d7e46131ed643bf8003b99b044e9' in version, str(version))
    if mode in ('all', 'statements'):
        for folder in ('signatures', 'definitions', 'endpoints'):
            f = VER/folder/f'{tag}.lean'
            compare(live(tag, env, f), f.with_suffix('.txt'))
        if tag == 'R13':
            compare(live(tag, env, VER/'Joint.lean'), VER/'Joint.txt')
    if mode in ('all', 'kernel'):
        compare(live(tag, env, '--run', VER/'kernel/Replay.lean', VER/'signatures'/f'{tag}.lean'),
                VER/'kernel'/f'{tag}.txt')
    if mode == 'oracles':
        body = live(tag, env, VER/'oracles'/f'{tag}.lean').decode()
        names = query(tag,'oracles','#print axioms ',n)
        check_axioms(body, names, allow_subset=True)
        print(f'{tag} matched {n} individual axiom queries')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['all', 'statements', 'entries', 'kernel', 'oracles'],
                        nargs='?', default='all')
    parser.add_argument('--fresh', action='store_true', help='build project imports without worktrees')
    opts = parser.parse_args()
    check_manifest()
    rows = [s.split() for s in read(VER/'revisions.tsv').splitlines()]
    if not opts.fresh:
        check_sources()
    with tempfile.TemporaryDirectory() as work:
        base = Path(work)/'build'
        packages = Path(os.environ.get('PACKAGES', REPO/'.lake/packages')).resolve()
        if opts.fresh:
            build(base, packages, int(os.environ.get('JOBS', '2')))
        for tag, sha, worktree, *numbers in rows:
            if opts.fresh:
                objects = base/tag
                libs = packages
            else:
                src = REPO.parent/worktree
                objects = src/'.lake/build/lib/lean'
                libs = src/'.lake/packages'

                def git_at(path, *args):
                    return subprocess.check_output(['git','-C',path,*args]).decode().strip()

                check(git_at(src,'rev-parse','HEAD') == sha, f'wrong revision {src}')
                git_at(src,'diff','--exit-code','HEAD','--','YangMills','lean-toolchain',
                       'lake-manifest.json','lakefile.lean')
                check(git_at(libs/'mathlib','rev-parse','HEAD') == MATHLIB, 'Mathlib revision')
            env = environment(objects, libs)
            run(tag, env, opts.mode, int(numbers[-1]))
            if opts.mode in ('all', 'entries'):
                compare(compare_entries(tag, env, objects, Path(work)/'entries'/tag),
                        VER/'kernel'/f'{tag}.entries')
    print('All selected live checks passed')


if __name__ == '__main__':
    main()
