"""Re-elaborate all project imports from source across three revisions."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from project import PINS, REPO, check, closure, dependencies, project


def environment(out, packages):
    libs = sorted(packages.resolve().glob('*/.lake/build/lib/lean'))
    check(any(p.parents[3].name == 'mathlib' for p in libs), 'need compiled external packages')
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])),
                LEAN_NUM_THREADS=os.environ.get('LEAN_NUM_THREADS', '2'))


def build(base, packages, jobs):
    check(jobs > 0, 'need positive worker count')
    base.mkdir(exist_ok=False, parents=True)
    old = None
    for tag in PINS:
        src = project(tag)
        directory = base / tag
        directory.mkdir()
        env = environment(directory, packages)
        for spec in json.loads((src/'lake-manifest.json').read_text())['packages']:
            revision = subprocess.check_output(['git', '-C', packages/spec['name'],
                                               'rev-parse', 'HEAD']).decode().strip()
            check(revision == spec['rev'], f"wrong {spec['name']} revision")
        version = subprocess.check_output(['lean','--version'],cwd=src,env=env).decode()
        check('00659f8e6071d7e46131ed643bf8003b99b044e9' in version, version)
        modules = closure(tag)
        graph, dirty = {}, set()
        for mod, path in modules.items():
            graph[mod] = set(dependencies((src/path).read_text()))
            if (not old or graph[mod] & dirty or not (project(old)/path).exists()
                    or (project(old)/path).read_bytes() != (src/path).read_bytes()):
                dirty.add(mod)

        def compile_one(mod):
            path = modules[mod]
            obj = path.with_suffix('.olean')
            (directory/obj).parent.mkdir(exist_ok=True, parents=True)
            if mod in dirty:
                subprocess.run(['lean', '-o', directory/obj, path], cwd=src, env=env, check=True)
            else:
                shutil.copyfile(base/old/obj, directory/obj)

        order = TopologicalSorter(graph)
        order.prepare()
        pending = {}
        with ThreadPoolExecutor(jobs) as pool:
            while order.is_active():
                for mod in order.get_ready():
                    pending[pool.submit(compile_one, mod)] = mod
                for task in wait(pending, return_when=FIRST_COMPLETED)[0]:
                    task.result()
                    mod = pending.pop(task)
                    order.done(mod)
                    if mod in dirty:
                        print('built', tag, mod, flush=True)
        print(f'{tag} compiled {len(dirty)} modules, reused {len(graph)-len(dirty)}', flush=True)
        old = tag


if __name__ == '__main__':
    build(Path(sys.argv[1]).resolve(),
          Path(os.environ.get('PACKAGES', REPO/'.lake/packages')).resolve(),
          int(os.environ.get('JOBS', '2')))
