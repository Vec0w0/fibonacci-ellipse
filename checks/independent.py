"""Exact linear-real verification with Z3. pip install z3-solver==4.15.4.0
For each n all sorted short lengths are allowed, including ties. Long lengths
appear in reverse order. All triples of labels are counted directly.
The scale is arbitrary: the smallest short distance is fixed at 1.
"""
from itertools import combinations
from math import comb
from time import monotonic
import sys
import z3 as z


def test(n, timeout=600000):
    fib, step = 0, 1
    for _ in range(n + 2):
        fib, step = step, fib + step
    target = 5 if n == 2 else fib
    k = comb(2 * n, 3) // 4 + n - 2
    S = z.Real('S')
    x = [z.Real(f'x{i}') for i in range(n)]
    lengths = x + [S - t for t in reversed(x)]
    solver = z.SolverFor('QF_LRA')
    solver.set(timeout=timeout)
    solver.add(x[0] == 1, S >= 2*x[-1], S < target)
    solver.add(*[a <= b for a, b in zip(x, x[1:])])
    outcomes = [a + b > c for a, b, c in combinations(lengths, 3)]
    solver.add(z.AtMost(*outcomes, k))
    start = monotonic()
    result = solver.check()
    print(f'n={n:2}   S<{target:5}   K<={k:4}   {str(result):7}   {monotonic()-start:.3f}s', flush=True)
    if result == z.sat:
        print(solver.model())
    if result == z.unknown:
        print(solver.reason_unknown())
    return result == z.unsat


if __name__ == '__main__':
    print('Z3', z.get_version_string(), flush=True)
    checks = [test(n) for n in range(2, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 16)]
    sys.exit(0 if all(checks) else 1)
