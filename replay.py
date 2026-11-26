"""Rebuild the finite proofs using Python 3.9+ and c++ with unsigned __int128."""
from gzip import decompress
from math import prod
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent

def run(*command):
    subprocess.run(command, cwd=ROOT, check=True)


def run_capture(*command):
    result = subprocess.run(command, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
    if result.stdout:
        print(result.stdout, end='', flush=True)
    return result.stdout

def check_witness():
    a = (34, 221, 289, 299, 323, 391, 437)
    p = (13, 17, 19, 23)
    t = prod(p)
    interval = range(96361, 96798)
    b = [t + x for x in (0, 13, 19, -23, 23, -51, -17, 17, 34)]
    if not (t == 96577 and len(interval) == max(a)
            and prod(a) == 2 * 13**2 * 17**6 * 19**2 * 23**3
            and len(set(b)) == 9 and all(x in interval for x in b)
            and prod(b) % prod(a) == 0
            and all(sum(x % q == 0 for q in p) <= 1 for x in interval if x != t)
            and [x for x in interval if x % 289 == 0] == [96526]
            and 96526 % 17**3 != 0 and all(x % 529 for x in interval)):
        raise ValueError('lower-bound witness mismatch')
    print('explicit lower-bound instance verified', flush=True)

if __name__ == '__main__':
    check_witness()
    captured = run_capture(sys.executable, ROOT / 'finite' / 'run.py')
    if captured.splitlines() != (ROOT / 'finite' / 'result512.txt').read_text().splitlines():
        raise ValueError('finite summary mismatch')
    if (ROOT / 'large' / 'verify_multigraphs.py').read_bytes() != (ROOT / 'gap' / 'verify_multigraphs.py').read_bytes():
        raise ValueError('multigraph verifier mismatch')
    run(sys.executable, ROOT / 'large' / 'verify_cofactors.py')
    with TemporaryDirectory() as temp:
        temp = Path(temp)
        binary = temp / 'pairs'
        run(os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
            ROOT / 'large' / 'verify_pairs.cpp', '-o', binary)
        run(binary)
        run(sys.executable, ROOT / 'gap' / 'verify.py', '--out', temp)
        if (temp / 'counts.csv').read_bytes() != (ROOT / 'gap' / 'counts.csv').read_bytes():
            raise ValueError('per-maximum counts mismatch')
        filename = 'terminal_certificates.tsv.gz'
        if decompress((temp / filename).read_bytes()) != decompress((ROOT / 'gap' / filename).read_bytes()):
            raise ValueError('terminal certificate archive mismatch')
    print('all checks passed', flush=True)
