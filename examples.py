"""Exact integer checks for the examples in the paper. Python 3.9+."""

from itertools import product


def quintic(s):
    return 25 * s**5 + 50 * s**3 + 45 * s + 8


def explicit(n):
    """Lift one residue in the coordinates of the Lean proof."""
    r, modulus = 0, 1
    for _ in range(n):
        target = 16 * r
        modulus *= 16
        x = 0
        for i in range(modulus.bit_length() - 1):
            v = (quintic(32 * x + 24) - 384) // 32
            if (v - target) & (1 << i):
                x += 1 << i
        r = x
    x = r + modulus * ((25 - r) * pow(modulus, -1, 27) % 27)
    s, z = 32 * x + 24, 4
    for _ in range(n):
        z *= 5 * s**2 + 3
        s, rem = divmod(quintic(s), 16)
        assert rem == 0 and s % 32 == 24
    w, rem = divmod(2 * s - 1, 135)
    assert w > 0 and rem == 0
    N = 15**3 * w**2
    t, rem = divmod(N + 1, z**3)
    assert rem == 0 and 2**n <= t <= 2700 * z
    assert (N + 1)**3 <= 2700**3 * z**12
    return x, z, t, w, N


def signed(word):
    b, modulus = 8, 16
    for sign in word:
        v = 0
        modulus *= 16
        for i in range(1, modulus.bit_length() - 1):
            if (quintic(v) - 16 * b) & (1 << i):
                v += 1 << i
        assert (quintic(v) - 16 * b) % modulus == 0
        b = sign * v % modulus
    s0 = b + modulus * ((14 - b) * pow(modulus, -1, 27) % 27)
    s, u = s0, 1
    for sign in reversed(word):
        assert s % 16 == 8 and s % 27 == 14
        u *= 5 * s**2 + 3
        s, rem = divmod(quintic(sign * s), 16)
        assert rem == 0
    assert s % 16 == 8 and s % 27 == 14
    w, rem = divmod(abs(2 * s - 1), 135)
    N = 15**3 * w**2
    assert rem == 0 and N > 0 and (N + 1) % u**3 == 0
    return s0, N


def pell(j):
    x, w = 5, 3
    for _ in range(3 * 5**(j - 1)):
        x, w = 2 * x + 3 * w, x + 2 * w
    assert x**2 - 3 * w**2 == -2 and x % 3 == 1
    u, b = (x - 1) // 3, 5**(j // 3)
    N = ((u - 1) * w)**2
    assert (x - 5) % 5**j == 0 and N - 1 == (x - 5) * u**3
    assert (N - 1) % (b * u)**3 == 0


def danilov(j, c):
    e = -5 + 16 * c * 7**(j - 1)
    assert e % 6 == 3
    z, w = 1, 0
    a = 2 if e > 0 else -2
    for _ in range(abs(e) // 3):
        z, w = a * z + 5 * w, z + a * w
    assert z**2 + 1 == 5 * w**2 and (2 * z + 11) % 7**j == 0
    u, v = 5 * (z**2 + 6 * z + 4), 25 * w * (z**2 + 9 * z + 19)
    J = 3375 * abs(2 * z + 11)
    assert v**2 - u**3 == (J if c > 0 else -J)
    for k in range(4, 9):
        b = 7**(j // k)
        D = J // b**k
        A, B, K = D**(k - 1) * u**3, D**(k - 1) * v**2, (b * D)**k
        assert abs(A - B) == K and min(A, B) > K
        assert A * J**6 == u**3 * (b * D)**(k + 5) * b**(5 * (k - 1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O to enable the checks.")
    sample = explicit(1)
    assert sample == (322, 2133351692, 2572060752827, 2720178524711908057,
                      24972877821275502497779777259472613965375)
    print("x, Z, T, w, N =", sample)
    for n in range(1, 5):
        explicit(n)
        rows = sorted(signed(word) for word in product((-1, 1), repeat=n))
        assert all(x < y and N < M for (x, N), (y, M) in zip(rows, rows[1:]))
        pell(n)
        for c in (-1, 2):
            danilov(n, c)
    print("Passed 4 fixed lifts, 30 signed trajectories, 4 Pell and 8 Danilov cases.")
