"""Check the release, match the displayed sources, and enumerate the small cases."""
import hashlib
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "A393032-Both.zip"
SHA256 = "982c6d3a6cc26160222b91562a1aa06109763e391ce92f33106ca8e8dd3bba41"

def require(cond, message):
    if not cond:
        raise ValueError(message)

def check_archive():
    require(hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() == SHA256, "archive digest")
    with zipfile.ZipFile(ARCHIVE) as z:
        entries = z.namelist()
        require(len(entries) == len(set(entries)) == 9741, "entry count")
        seen = set()
        for line in z.read("SHA256SUMS.txt").decode().splitlines():
            digest, name = line.split("  ", 1)
            require(name not in seen and hashlib.sha256(z.read(name)).hexdigest() == digest, name)
            seen.add(name)
        require(seen | {"SHA256SUMS.txt"} == set(entries) and len(seen) == 9740, "manifest")
        for key in ("BothAnswers393032.lean", "First125.lean", "Terms.txt", "TermsSix.txt",
                    "moduleChecks/central/Final393032.lean", "sixChecks/steps/BothAnswers393032.txt",
                    "checked942/ATTRIBUTION.md", "checked942/LICENSE"):
            require(z.read(key) == (ROOT / Path(key).name).read_bytes(), key)
        require(z.read("BothAnswers393032.lean") ==
                z.read("sixChecks/steps/BothAnswers393032.lean"), "joint theorem")
    print("Verified the archive, 9,740 manifest entries and the displayed source copies.")

def small(limit=2879):
    # List all sums with bases >= 2. Each nonempty list has exactly one
    # extension at the front by a power of 1, adding one to its value.
    counts = [0] * (limit + 1)
    counts[1] = 1
    def visit(total, first, maximum):
        b = first
        while b*b + total <= limit:
            power = b*b
            e = 2
            while e <= maximum and total + power <= limit:
                s = total + power
                counts[s] += 1
                if s < limit:
                    counts[s+1] += 1
                if e > 2:
                    visit(s, b+1, e-1)
                power *= b
                e += 1
            b += 1
    visit(0, 2, limit.bit_length()-1)
    for m, filename, expected, last in [(5, "Terms.txt", 125, 2879), (6, "TermsSix.txt", 103, 2447)]:
        terms = [n for n,v in enumerate(counts) if v == m]
        rows = [tuple(map(int, line.split())) for line in (ROOT / filename).read_text().splitlines()]
        require(rows == list(enumerate(terms, 1)) and len(terms) == expected and terms[-1] == last, filename)
        print(f"Through {limit}, count {m} occurs {expected} times and ends at {last}.")
    require(all(counts[i] >= 7 or i == 2879 for i in range(2448,limit+1)), "lower bound")

if __name__ == "__main__":
    check_archive()
    small()
    print("The all-integer results require Lean. Follow the rebuild steps in the README.")
