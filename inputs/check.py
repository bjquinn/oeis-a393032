"""Reproduce the standalone input proof and optionally check its exact target in a built archive."""
import argparse
from ast import literal_eval
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
CASES = [624, 768, 696, 396, 456, 504, 468, 420, 432, 480]
REPORTS = ["complete", "exactResidues", "supplied", "least", "independent", "allSupplied", "sufficient"]


def inventory(text):
    """Check the numbers of columns, all periods and all offsets directly against the published archive."""
    total = count = 0
    with ZipFile(HERE.parent / "A393032-Both.zip") as z:
        for e in CASES:
            periods = literal_eval(text.split(f"def p{e} : List Nat := ")[1].splitlines()[0])
            plan = z.read(f"wirePlans/grid{e}.txt").splitlines()[0]
            if periods != list(map(int, plan.split())):
                raise ValueError(f"Period mismatch at {e}")
            fs = text.split(f"def f{e} : List Family := ")[1].split(f"def c{e} ")[0]
            offsets = list(map(int, re.findall(r"⟨(\d+),", fs)))
            old = z.read(f"moduleChecks/grid/CompleteGrid{e}.lean").decode()
            if not offsets or offsets != list(map(int, re.findall(r"\((\d+),.projection", old))):
                raise ValueError(f"Offset mismatch at {e}")
            for i in range(len(offsets)):
                col = z.read(f"moduleChecks/grid/Several{e}x{i}.lean").decode()
                args = col.split("BuildProjection.project", 1)[1].splitlines()[0]
                if literal_eval("[" + args.rsplit(" [", 1)[1]) != periods:
                    raise ValueError(f"Column period mismatch at {e}, {i}")
            total += len(periods) * len(offsets)
            count += len(offsets)
    print(f"{len(CASES)} grids, {count} columns and {total} projected masks")


def literal_target(text, high):
    # Replace the local support definitions with the real archive modules.
    # Reuse the original statement only. Never import the completed theorem.
    src = (high / "CompletedGrids.lean").read_text(encoding="utf8")
    goal = src.split("public theorem gridProofs :\n")[1].split(" :=\n")[0]
    if goal.count("Flexible [") != len(CASES) or goal.count("⟨") != 56:
        raise ValueError("Unexpected grid statement")
    core = text[text.index("namespace Input\n"):]
    old = " ∧\n".join("  Flexible f" + str(e) for e in CASES)
    if core.count(old) != 1:
        raise ValueError("Unexpected compact conclusion")
    return "import Flex393032\n\nnamespace OMA.Linear393032\n" + core.replace(old, goal)


def run(lean, text, high, negative):
    name = "InputLiteral" if high else "AllInputs"
    if negative:
        if "⟨2048," not in text:
            raise ValueError("Expected first offset")
        text = text.replace("⟨2048,", "⟨2049,", 1)
        name += "Wrong"
    data = text.encode()
    print(name, len(data), "bytes", sha256(data).hexdigest(), flush=True)
    with tempfile.TemporaryDirectory(prefix="inputs393032-") as tmp:
        path = Path(tmp) / (name + ".lean")
        path.write_bytes(data)
        env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(high) if high else tmp)
        start = time.monotonic()
        proc = subprocess.run([lean, "-j1", "-s65536", "-DElab.async=false", path.name],
                              cwd=tmp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = proc.stdout.decode("utf8", errors="replace")
    print(round(time.monotonic() - start, 2), "seconds")
    if negative and proc.returncode and "type mismatch" in log.lower() and "Supplied p624 f624 c624" in log:
        print("The altered offset was rejected.")
        return
    if negative or proc.returncode or any(k in log for k in ("PANIC", "sorryAx", "error:", "warning:")):
        raise RuntimeError(log[:1600] or "Expected rejection")
    for key in REPORTS:
        pattern = r"'OMA\.Linear393032\.Input\." + key + r"' depends on axioms: \[([^\]]*)\]"
        reports = re.findall(pattern, log)
        if len(reports) != 1 or set(reports[0].split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError("Unexpected axiom report for " + key)
    print(log.rstrip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--high", type=Path, help="Also check against the original OUTPUT/high modules and statement")
    parser.add_argument("--negative", action="store_true", help="With --high, also test a wrong offset")
    args = parser.parse_args()
    if args.negative and not args.high:
        parser.error("--negative requires --high")
    source = (HERE / "AllInputs.lean").read_text(encoding="utf8")
    inventory(source)
    run(args.lean, source, None, False)
    if args.high:
        high = args.high.resolve()
        target = literal_target(source, high)
        run(args.lean, target, high, False)
        if args.negative:
            run(args.lean, target, high, True)
