"""Recompute the entire M=513..12347 certificate (Python 3.8+, C++17)."""
import argparse
import csv
import gzip
import hashlib
import io
import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import prod
from pathlib import Path
from terminal import find_slots, verify_slots

ROOT = Path(__file__).resolve().parent
RANGES = ((513, 2000), (2001, 4500), (4501, 8000), (8001, 12347))
FIELDS = ("M", "eligible_M", "candidates", "branches", "leaves", "unique_targets",
          "one_modulus", "separate_primes", "two_moduli", "five_pairs", "terminal")


def run(working, output, workers):
    binary = working / "enumerate"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                    str(ROOT / "enumerate.cpp"), "-o", str(binary)], check=True)
    graph = subprocess.check_output([sys.executable, str(ROOT / "verify_multigraphs.py")], text=True)
    print(graph.strip(), flush=True)

    def segment(pair):
        low, high = pair
        counts = working / f"{low}.csv"
        hard = working / f"{low}.hard"
        with counts.open("w") as stream:
            subprocess.run([binary, str(low), str(high), hard], stdout=stream, check=True)
        return low, high, counts, hard

    output.mkdir(parents=True, exist_ok=True)
    sums = Counter()
    hard_by_max = Counter()
    targets_seen = set()
    hard_count = 0
    counts_path = output / "counts.csv"
    certs_path = output / "terminal_certificates.tsv.gz"
    with ThreadPoolExecutor(max_workers=workers) as pool, counts_path.open("w", newline="") as out_counts,             certs_path.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed,             io.TextIOWrapper(compressed, encoding="ascii", newline="") as out_certs:
        writer = csv.writer(out_counts, lineterminator="\n")
        writer.writerow(FIELDS)
        out_certs.write("M\tseven_moduli\tcumulative_gcd_slots\n")
        for low, high, counts, hard in pool.map(segment, RANGES):
            expected = low
            declared = {}
            for line in counts.read_text().splitlines():
                values = list(map(int, line.split(",")))
                if len(values) != len(FIELDS) or min(values) < 0:
                    raise ValueError(("malformed count", line))
                m, eligible, candidates, branches, leaves, distinct, *outcomes = values
                if (m != expected or eligible not in (0, 1) or distinct > leaves or
                        distinct != sum(outcomes) or (not eligible and any(values[2:]))):
                    raise ValueError(("inconsistent count", line))
                declared[m] = outcomes[-1]
                sums.update(dict(zip(FIELDS[1:], values[1:])))
                writer.writerow(values)
                expected += 1
            if expected != high + 1:
                raise ValueError(("incomplete range", low, high))
            for line in hard.read_text().splitlines():
                tag, ms, *items = line.split()
                m = int(ms)
                moduli = tuple(map(int, items))
                if tag != "hard" or not low <= m <= high:
                    raise ValueError(("invalid terminal target", line))
                key = m, prod(moduli)
                if key in targets_seen:
                    raise ValueError(("duplicate terminal product", line))
                targets_seen.add(key)
                factors = find_slots(m, moduli)
                verify_slots(m, moduli, factors)
                out_certs.write(f"{m}\t{' '.join(items)}\t{' '.join(map(str, factors))}\n")
                hard_by_max[m] += 1
                hard_count += 1
            if any(hard_by_max[m] != declared[m] for m in range(low, high + 1)):
                raise ValueError(("terminal rows omitted", low, high))
            print(f"{low}..{high} passed, {sum(declared.values())} explicit terminal certificates", flush=True)
    if hard_count != sums["terminal"]:
        raise ValueError("incorrect total")
    print("maximum_values", RANGES[-1][1] - RANGES[0][0] + 1)
    for field in FIELDS[1:]:
        print(field, sums[field])
    print("counts_sha256", hashlib.sha256(counts_path.read_bytes()).hexdigest())
    # Hash the plain text to be independent of gzip implementation.
    print("terminal_text_sha256", hashlib.sha256(gzip.decompress(certs_path.read_bytes())).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        temp = Path(temporary)
        run(temp, args.out or temp, args.workers)
