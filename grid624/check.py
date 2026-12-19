"""Verify the standalone E=624 certificate. Optionally compare with a built archive."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "Coverage624.lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def same_data(text, high, lean):
    # Check the definitions that occur in the archive's conclusion.
    with ZipFile(HERE.parent / "A393032-Both.zip") as archive:
        for name, symbols in [
            ("Linear", ["Reach", "mask"]),
            ("ModProject", ["shift"]),
            ("ModOverlap", ["stack", "meet", "Round", "weave"]),
            ("Screen", ["Strip", "biased", "rightCube", "periodOK", "selected", "usableIndex", "screened"]),
            ("Joint", ["Joint", "Several", "Family", "Supplied"]),
            ("Flex", ["Checked", "Flexible"]),
        ]:
            data = archive.read("moduleChecks/grid/" + name + "393032.lean").decode("utf8")
            for key in symbols:
                definition = re.search(r"^(?:def|structure|abbrev) " + key + r" .*?(?=\n\n)", data, re.M | re.S)
                if definition is None or definition.group(0) not in text:
                    raise RuntimeError("Different definition for " + key)
    print("The grid definitions match the published archive.")
    if not high:
        return
    # Ask Lean to compare all five ordered families with the literal 624 target.
    old = (high / "CompletedGrids.lean").read_text(encoding="utf8")
    target = old.split("public theorem gridProofs :\n")[1].split("] ∧")[0].strip() + "]"
    if not target.startswith("Flexible [") or target.count("⟨") != 5:
        raise RuntimeError("Unexpected original target")
    groups = re.findall(r"^def m\d+ : List Nat := .*?$", text, re.M)
    if len(groups) != 18:
        raise RuntimeError("Unexpected number of groups")
    compare = "import Flex393032\nopen OMA.Linear393032\nnamespace Compare\n"
    compare += "\n".join(groups) + "\n"
    compare += text[text.index("def evenChoice :"):text.index("def suppliedBits :")]
    compare += "theorem same : Flexible fam = (" + target + ") := rfl\n#print axioms same\nend Compare\n"
    run("Same624", compare, high, lean)


def run(name, text, high, lean):
    data = text.encode()
    print(name, len(data), "bytes", sha256(data).hexdigest(), flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with tempfile.TemporaryDirectory(prefix="grid624-") as tmp:
        env["LEAN_PATH"] = str(high) if high else tmp
        path = Path(tmp) / (name + ".lean")
        path.write_bytes(data)
        start = time.monotonic()
        result = subprocess.run([lean, "-s65536", "-j1", "-DElab.async=false", path.name],
                                env=env, cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = result.stdout.decode("utf8", errors="replace")
    print(log.rstrip())
    print("Elapsed seconds", round(time.monotonic() - start, 2))
    if result.returncode or any(s in log for s in ("sorryAx", "error:", "PANIC", "declaration uses")):
        raise RuntimeError(name + " failed")
    if name == "Same624":
        if "'Compare.same' depends on axioms: [propext]" not in log:
            raise RuntimeError("Unexpected report for the literal comparison")
        return
    for key in ["supply624", "root16384", "consolidated624", "threeOnly", "plain624"]:
        reports = re.findall(r"'OMA\.Linear393032\." + key + r"' depends on axioms: \[([^\]]*)\]", log)
        if len(reports) != 1 or set(reports[0].split(", ")) != STANDARD:
            raise RuntimeError("Unexpected axiom report for " + key)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--high", type=Path, help="Also check against the generated OUTPUT/high directory")
    parser.add_argument("--compare-only", action="store_true", help="Only check the data and the literal target")
    args = parser.parse_args()
    if args.compare_only and not args.high:
        parser.error("--compare-only requires --high")
    lean = args.lean
    src = SOURCE.read_text(encoding="utf8")
    if len(src.encode()) > 524288 or re.findall(r"^import .*$", src, re.M) != ["import Std"]:
        raise ValueError("Unexpected size or imports")
    same_data(src, args.high.resolve() if args.high else None, lean)
    if not args.compare_only:
        run("Coverage624", src, None, lean)
