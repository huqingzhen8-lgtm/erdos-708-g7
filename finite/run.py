"""Universal finite bounds for M <= limit. Python 3.8+ and a C++17 compiler."""
import argparse
import os
import subprocess
import tempfile
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
from groups import solve as group_certificate

HERE = Path(__file__).resolve().parent


def build(source, directory):
    binary = Path(directory, source)
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", str(HERE / (source + ".cpp")),
                    "-o", str(binary)], check=True)
    return binary


def factor_certificate(product, maximum, budget):
    @lru_cache(None)
    def works(target, k):
        if target <= maximum:
            return True
        if k <= 1 or target > maximum ** k:
            return False
        for divisor in range(maximum, 0, -1):
            if target % divisor == 0:
                quotient = target // divisor
                if gcd(quotient, divisor) <= maximum // k and works(quotient, k - 1):
                    return True
        return False
    return works(product, budget)


def check_size(enum, crt, n, upper):
    budget = n + 2
    seen = set()
    crt_cases = []
    sets = fact = groups = 0
    with subprocess.Popen([enum, str(budget + 1), str(upper), str(budget)],
                          stdout=subprocess.PIPE, text=True) as process:
        for line in process.stdout:
            fields = line.split()
            if fields[0] == "M":
                m = int(fields[1])
                if m in seen:
                    raise ValueError(line)
                seen.add(m)
                sets += int(fields[3])
            elif fields[0] == "hard":
                m = int(fields[1][1:-1])
                moduli = tuple(map(int, fields[2:]))
                if len(moduli) != n or max(moduli) != m:
                    raise ValueError(line)
                fact += 1
                if factor_certificate(prod(moduli), m, budget):
                    continue
                if n == 7 and m >= 100 and group_certificate(moduli):
                    groups += 1
                    continue
                crt_cases.append(" ".join(map(str, (m, *moduli))))
            else:
                raise ValueError(line)
        if process.wait():
            raise RuntimeError("Enumerator failed")
    if seen != set(range(budget + 1, upper + 1)):
        raise ValueError("Incomplete range of maxima")
    rows = subprocess.run([crt], input="\n".join(crt_cases), capture_output=True,
                          check=True, text=True).stdout.splitlines()
    if len(rows) != len(crt_cases) or not all(r.endswith(" OK") for r in rows):
        raise RuntimeError("Unresolved residue cases")
    period = max([int(row.split()[2]) for row in rows] or [0])
    print(f"n={n}, bound={budget}, M<={upper}, maxima_enumerated={len(seen)}, "
          f"sets={sets}, factor_tests={fact}, group_rescues={groups}, "
          f"CRT_cases={len(rows)}, largest_period={period}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int, nargs="?", default=512)
    options = parser.parse_args()
    if not 10 <= options.limit <= 512:
        parser.error("limit must be between 10 and 512")
    with tempfile.TemporaryDirectory() as directory:
        high = build("check_high_groups", directory)
        enum = build("enumerate", directory)
        crt = build("check_shifts", directory)
        last = subprocess.check_output([high], text=True).splitlines()[-1]
        print("High-prime group check:", last, flush=True)
        for n in (6, 7):
            check_size(enum, crt, n, options.limit)
