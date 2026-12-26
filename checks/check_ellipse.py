"""用 Python 3.9+ 运行，无第三方依赖。有限枚举仅用于检验推导。
x 是各点较短的距离，S 是每对距离之和。保留整数，故公式中的 S
对应这里的 S / x[0]。相同长度按不同下标计数。
"""
from itertools import combinations, combinations_with_replacement
from math import comb


def ge(a, b, k):
    """精确判定 a >= b * (8/7)**k，避免负指数产生浮点误差。"""
    if k >= 0:
        return a * 7**k >= b * 8**k
    return a * 8**(-k) >= b * 7**(-k)


def direct_count(x, S):
    lengths = sorted(v for t in x for v in (t, S - t))
    return sum(u + v > w for u, v, w in combinations(lengths, 3))


def verify(x, S, F, brute=True):
    n = len(x)
    a = b = p = h = d = 0
    z = [x[0]]
    target = F[n + 2] * x[0]
    for j in range(1, n):
        z.append(min(2 * z[-1], x[j]))
        d += x[j] >= 2 * x[j - 1]
        p += sum(x[j] < 2 * xi for xi in x[:j - 1])
        for i in range(j):
            h += (2 * x[i] + x[j] > S) + (x[i] + 2 * x[j] > S)
            for k in range(i):
                a += x[k] + x[i] > x[j]
                b += x[k] + x[i] + x[j] > S
        # 公式 (3) 使用从 1 开始的下标，Python 从 0 开始。
        H = F[n - j + 2] * z[j] + F[n - j + 1] * z[j - 1]
        t = int(3 * z[j - 1] > 2 * z[j])
        assert ge(H, target, d - 1 - 3 * a - p + t), (x, j, S)
    extra = n - 1 - d + p + 3 * a + 3 * b + h
    if brute:
        assert 4 * (direct_count(x, S) - extra) == comb(2 * n, 3), (x, S)
    if n == 2:
        assert extra > 0 or S >= 5 * x[0], (x, S)
    else:
        assert ge(S, H, -h - t), (x, S, 'eq. 5')
        assert ge(S, target, n - 2 - extra), (x, S, 'eq. 1')
    return extra


def main():
    if not __debug__:
        raise RuntimeError('请去掉 -O 或 -OO 参数以启用断言。')
    F = [0, 1]
    for _ in range(101):
        F.append(F[-1] + F[-2])
    total = 0
    for n in range(2, 9):
        count = 0
        for S in range(2, 21):
            for x in combinations_with_replacement(range(1, S // 2 + 1), n):
                verify(x, S, F)
                count += 1
        total += count
        print(f'n = {n}, checked {count:,}')
    assert total == 140877
    assert direct_count([1, 1, 2, 3, 5], 13) == 33
    # n=2 时，正文加强式 (1) 的反例。原命题仍成立。
    assert verify([1, 1], 2, F) == 3 and not ge(2, 3, -3)
    for n in range(3, 101):
        assert verify(F[1:n + 1], F[n + 2], F, brute=n < 15) == n - 2
    print(f'Passed {total:,} grid cases and 98 Fibonacci constructions.')


if __name__ == '__main__':
    main()
