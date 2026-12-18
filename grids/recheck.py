"""Compile the smaller grid proofs in isolation, then check the original combined theorem."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
AX = {"propext", "Classical.choice", "Quot.sound"}

def run(lean, high, out, module, source, theorem=None, *, export=True):
    data = source.encode("utf-8")
    (out / (module + ".lean")).write_bytes(data)
    print(module, len(data), "bytes", hashlib.sha256(data).hexdigest(), flush=True)
    paths = [str(out)]
    if high:
        paths.append(str(high))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
    t = time.monotonic()
    flags = ["-o", module+".olean"] if export else []
    result = subprocess.run([lean, "-s65536", "-j1", "-DElab.async=false",
                             *flags, module+".lean"], cwd=out, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = result.stdout.decode("utf-8", errors="replace")
    (out / (module + ".txt")).write_bytes(result.stdout)
    print(log[-1800:], round(time.monotonic()-t, 2), "seconds", flush=True)
    if result.returncode or any(s in log for s in ("sorryAx", "declaration uses", "PANIC", "error:")):
        raise RuntimeError(f"Lean failed for {module}")
    for name in ([] if theorem is None else [theorem] if isinstance(theorem,str) else theorem):
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[(.*?)\]",log,re.S)
        if not match or set(re.split(r",\s*",match.group(1))) != AX:
            raise RuntimeError(f"Unexpected axiom report for {name}")

def grid_source(high, nine):
    s = (high / "CompletedGrids.lean").read_text(encoding="utf-8")
    for e in (420,432,480):
        if s.count(f"import CompleteGrid{e}\n") != 1 or s.count(f"covered{e}") != 1:
            raise ValueError("Unrecognized combined theorem")
    if nine:
        s = s.replace("import CompleteGrid480\n","import Thin480\n").replace("covered480","coveredThin480")
    return s

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--high",type=Path,help="The archive's already built OUTPUT/high directory")
    parser.add_argument("--lean",default="lean",help="Lean 4.33.1 executable")
    parser.add_argument("--nine",action="store_true",help="Use the nine-period proof for E = 480")
    parser.add_argument("--plain",action="store_true",help="Only run the standalone primary menu proof")
    parser.add_argument("--output",type=Path,help="New directory for the output and logs")
    opts = parser.parse_args()
    lean = shutil.which(opts.lean)
    if not lean:
        raise SystemExit("Lean is required")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, "--version"],text=True)
    if "4.33.1" not in version:
        raise SystemExit("Use Lean 4.33.1 to match the archive")
    print(version.strip(),flush=True)
    if not opts.plain and not opts.high:
        parser.error("--high is required for the grid proof")
    if opts.output:
        out = opts.output.resolve()
        out.mkdir(parents=True,exist_ok=False)
    else:
        out = Path(tempfile.mkdtemp(prefix="check393032-",dir=Path.cwd()))
    print("Proof output",out,flush=True)
    def read(name):
        return (HERE / (name + ".lean")).read_bytes().decode("utf-8")
    if opts.plain:
        names = ["OMA.Linear393032."+s for s in ("primary","originalMenu","smallRange")]
        run(lean,None,out,"Primary480",read("Primary480"),names,export=False)
        return
    high = opts.high.resolve()
    combined = grid_source(high,opts.nine)
    for n in ["Flex393032"]+[f"Several{e}x{j}"for e in (420,432,480)for j in range(8 if e==480 else 6)]:
        if not (high / (n+".olean")).is_file():
            raise SystemExit(f"Missing original compiled input {n} in {high}")
    for n in ("Code","Pruned","Multi"):
        run(lean,high,out,n,read(n))
    for e in (420,432,480):
        alt = opts.nine and e == 480
        n = ("Thin" if alt else "CompleteGrid")+str(e)
        theorem = ("coveredThin" if alt else "covered")+str(e)
        run(lean,high,out,n,read(n),theorem)
    run(lean,high,out,"CompletedGrids",combined,"gridProofs")

if __name__ == "__main__":
    main()
