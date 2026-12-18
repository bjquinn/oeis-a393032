"""Build the compressed tables and their first consumer from a clean directory."""
from pathlib import Path
import os
import re
import subprocess
import sys
import time

from audit import main as compare, out, z

PREFIX = "moduleChecks/late/"
BLOCK = re.compile(r"BandBlock\d+")
IMPORT = re.compile(r"(?m)^(?:(?:public|meta|private) )*import (\S+)")
GOAL = "A393032Bands"

def sources():
    ordered = {}
    def visit(name):
        if name in ordered or name.split(".")[0] == "Mathlib":
            return
        assert re.fullmatch(r"\w+", name), name
        if BLOCK.fullmatch(name):
            src = (out / (name + ".lean")).read_bytes()
        else:
            src = z.read(PREFIX + name + ".lean")
        for dep in IMPORT.findall(src.decode("utf-8-sig")):
            visit(dep)
        ordered[name] = src
    visit(GOAL)
    assert len(ordered) == 34
    assert sum(bool(BLOCK.fullmatch(n)) for n in ordered) == 12
    return ordered

def reports(s):
    return {n: set(a.replace("\n", "").split(", ")) for n,a in
            re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)}

def main():
    if len(sys.argv) != 2:
        raise SystemExit("Supply a new, empty output directory")
    target = Path(sys.argv[1]).resolve()
    target.mkdir(parents=True,exist_ok=True)
    if any(target.iterdir()):
        raise SystemExit("Choose an empty output directory")
    compare()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    libs = [str(Path(x).resolve()) for x in env.get("LEAN_PATH","").split(os.pathsep) if x]
    env["LEAN_PATH"] = os.pathsep.join([str(target), *libs])
    total = 0
    for name,src in sources().items():
        print("Checking",name,flush=True)
        (target/(name+".lean")).write_bytes(src)
        args = ["lean","-j1","-s65536","-DElab.async=false","-o",name+".olean",name+".lean"]
        start = time.monotonic()
        proc = subprocess.run(args,cwd=target,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (target/(name+".txt")).write_bytes(proc.stdout)
        text = proc.stdout.decode("utf-8")
        if proc.returncode or "sorryAx" in text or "declaration uses 'sorry'" in text:
            raise RuntimeError(text[-1800:])
        if BLOCK.fullmatch(name) or name == GOAL:
            checked = reports(text)
            expected = reports(z.read(PREFIX+name+".txt").decode("utf-8"))
            assert checked == expected and checked, name
            assert all(a <= {"propext","Quot.sound","Classical.choice"} for a in checked.values())
            total += len(checked)
        print(f"Passed in {time.monotonic()-start:.2f} s",flush=True)
    assert total == 67
    print("Checked 28 table proofs and matched 39 reports for the joining module.")

if __name__ == "__main__":
    main()
