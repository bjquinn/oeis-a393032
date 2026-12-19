"""Check a standalone calculation or compare the concrete masks to an archive build."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

source = Path(__file__).resolve().parent
allowed = {"propext", "Classical.choice", "Quot.sound"}

def check(lean, name, high=None, compare=False):
    n = 0 if name in ("FirstColumn480","UniversalFirst") else 1
    report = "firstColumn" if n == 0 else "secondColumn"
    src = (source / (name + ".lean")).read_bytes()
    if compare:
        src += compare_suffix()
    print(name, len(src), "bytes", hashlib.sha256(src).hexdigest(), flush=True)
    if len(src) > 524288 or not src.startswith(b"import Std\n"):
        raise ValueError("Unexpected source")
    if high:
        module = f"Several480x{n}"
        if not (high / (module + ".olean")).is_file():
            raise FileNotFoundError(f"Missing {module} in {high}")
        ns = ["OMA.Rebuilt480","OMA.Dense480"][n]
        if n == 0:
            # The archive already declares the original Reach and Holds names.
            src = src.replace(b"OMA.Linear393032", b"OMA.Rebuilt480")
        src = (f"module\nimport {module}\n".encode() + src +
               f"\nset_option maxHeartbeats 15000000 in\ntheorem same : {ns}.values = "
               f"projection480x{n}.values := by decide +kernel\n#print axioms same\n".encode())
    with tempfile.TemporaryDirectory(prefix="column480-") as d:
        path = Path(d) / (name + ".lean")
        path.write_bytes(src)
        env = dict(os.environ, LEAN_PATH=str(high) if high else d, LEAN_NUM_THREADS="1")
        t = time.monotonic()
        result = subprocess.run([lean,"-j1","-s65536","-DElab.async=false",path.name],
                                cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log = result.stdout.decode("utf-8",errors="replace")
    print(log[-1200:],round(time.monotonic()-t,2),"seconds",flush=True)
    if result.returncode or any(x in log for x in ("PANIC","sorryAx","error:","declaration uses")):
        raise RuntimeError("Lean failed on " + name)
    for key in ([report,"same"] if high else [report,"sameHoles"] if compare else [report]):
        hits = re.findall(r"\."+key+r"' depends on axioms:\s*\[([^\]]*)\]",log)
        if len(hits)!=1 or not set(re.split(r",\s*",hits[0])) <= allowed:
            raise RuntimeError("Check the axiom report for " + key)

def compare_suffix():
    """Extract the hints from the concrete file for a separate equality test."""
    text = (source / "FirstColumn480.lean").read_text(encoding="utf-8")
    fields = re.findall('def g(\\d+) : Nat := \\(show Entry \\(f(\\d+) (\\d+) (\\d+) (\\d+)\\).2', text)
    records = {int(j): f"({w},{k},{n},{x})" for j,k,w,n,x in fields}
    if len(records) != 79:
        raise ValueError("Unexpected candidate format")
    data = ",\n  ".join(records.get(j,"(0,0,0,0)") for j in range(128))
    template = """
namespace OriginalList
def expand (w : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, n, x => if n = 0 then (0,0) else (x,if x+1 = 1 <<< w then 0 else 1 <<< x)
  | k+1, n, x =>
    if n = 0 then (0,0) else
    let m := n/2
    let radix := 1 <<< (w*m)
    let a := expand w k m (x%radix)
    let b := expand w k (n-m) (x/radix)
    (a.1+b.1,a.2 ||| (b.2 <<< a.1))

def packed : List (Nat × Nat × Nat × Nat) := [
  RECORDS]

def holes (j : Nat) : Nat :=
  let a := packed.getD j (0,0,0,0)
  (expand a.1 a.2.1 a.2.2.1 a.2.2.2).2

def Missing (m : Nat) : Prop := (holes (m/33554432)).testBit (m%33554432) = true


def Same (i n : Nat) := ∀ b : Nat, i ≤ b → b < i+n → OMA.Linear393032.holes b = holes b

theorem step {j n : Nat} (h : OMA.Linear393032.holes j = holes j) (t : Same (j+1) n) :
    Same j (n+1) := by
  intro b lo hi
  by_cases e : j=b
  · exact e ▸ h
  exact t b (by omega) (by omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4096 in
theorem sameHoles : Same 0 128 := by
  iterate 128
    refine step ?_ ?_
    decide +kernel
  intro b lo hi
  omega
#print axioms sameHoles
end OriginalList
"""
    return template.replace("RECORDS",data).encode("utf-8")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default="lean")
    p.add_argument("--high",type=Path,help="Compare all 17 masks to OUTPUT/high from the original build")
    p.add_argument("--only",choices=["first","second"])
    p.add_argument("--compare-list",action="store_true",help="Recheck the 128 first-column blocks against the compact candidate data")
    args = p.parse_args()
    if args.compare_list and (args.high or args.only=="second"):
        p.error("--compare-list applies to the standalone first column")
    if args.compare_list:
        args.only="first"
    lean = shutil.which(args.lean)
    if not lean:
        raise SystemExit("Lean 4.33.1 is required")
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean,"--version"],text=True)
    if "4.33.1" not in version:
        raise SystemExit("Use Lean 4.33.1 to match the archive")
    print(version.strip(),flush=True)
    for label in ("first","second"):
        if not args.only or args.only == label:
            name = label.capitalize()+"Column480" if args.high else "Universal"+label.capitalize()
            check(lean,name,args.high.resolve() if args.high else None,args.compare_list)

if __name__=="__main__":
    main()
