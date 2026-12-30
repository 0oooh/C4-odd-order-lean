"""Run from the extracted directory using lake env python3 verify.py."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?(\S+)\s*$", re.MULTILINE)
AXIOM = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", re.MULTILINE)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def inspect_sources():
    sources = {p.stem: p.read_text(encoding="utf-8") for p in (ROOT / "src").glob("*.lean")}
    graph = {}
    def visit(m):
        if m in graph:
            return
        require(m in sources, f"Missing module {m}")
        deps = [d for d in IMPORT.findall(sources[m]) if d.split(".")[0] != "Mathlib"]
        graph[m] = deps
        for dep in deps:
            visit(dep)
    visit("OddAudit")
    require(set(graph) == set(sources), f"Unreachable modules: {set(sources)-set(graph)}")
    require(len(graph) == 102, f"Unexpected module count {len(graph)}")
    return sources, graph


def verify_files():
    for line in (ROOT/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        require(sha256((ROOT/name).read_bytes()).hexdigest() == expected, f"Hash mismatch: {name}")


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=1, help="simultaneous Lean processes")
    args = parser.parse_args()
    require(args.j >= 1, "Set -j to a positive integer")
    os.chdir(ROOT)
    verify_files()
    sources, graph = inspect_sources()
    version = subprocess.check_output(["lean","--version"], text=True).strip()
    print(version, flush=True)
    require("version 4.36.0," in version, "Run under the bundled lean-toolchain pin")
    packages = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    for p in packages:
        loc = ROOT/".lake"/"packages"/p["name"]
        actual = subprocess.check_output(["git","-C",str(loc),"rev-parse","HEAD"], text=True).strip()
        require(actual == p["rev"], f"Dependency revision mismatch: {p['name']}")
        print("Pinned", p["name"], actual, flush=True)
    require("LEAN_PATH" in os.environ, "Use lake env python3 verify.py")
    with tempfile.TemporaryDirectory(prefix="odd-c4-") as tmp:
        env = os.environ.copy()
        paths = [str((ROOT/".lake"/"packages"/p["name"]/".lake"/"build"/"lib"/"lean").resolve())
                 for p in packages]
        env["LEAN_PATH"] = os.pathsep.join([tmp] + paths)
        env["LEAN_NUM_THREADS"] = env.get("LEAN_NUM_THREADS","2")
        def build(m):
            proc = subprocess.run(["lean","-DwarningAsError=true","-R","src",
                "-o",str(Path(tmp)/(m+".olean")),"src/"+m+".lean"], env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
            data = proc.stdout
            require(proc.returncode == 0 and not re.search(r"warning:|error:|sorryAx",data),
                    f"Failed to compile {m}\n{data}")
            axioms = AXIOM.findall(data)
            expected = len(re.findall(r"^#print axioms ", sources[m], re.MULTILINE))
            require(len(axioms) == expected, f"Incomplete axiom report for {m}\n{data}")
            for name, used in axioms:
                require(set(used.split(", ")) <= ALLOW, f"Unexpected axiom: {name} [{used}]")
            return data, len(axioms)
        order = TopologicalSorter(graph)
        order.prepare()
        count = total = 0
        running = {}
        with ThreadPoolExecutor(max_workers=args.j) as pool:
            while order.is_active():
                for m in order.get_ready():
                    running[pool.submit(build, m)] = m
                done, _ = wait(running,return_when=FIRST_COMPLETED)
                for job in done:
                    m = running.pop(job)
                    data, n = job.result()
                    count += 1
                    total += n
                    print(f"Building {m}\n{data}", end="", flush=True)
                    order.done(m)
        print(f"PASS: {count} modules, {total} axiom reports, warnings treated as errors.")


if __name__ == "__main__":
    run()
