"""Exact multiplicities of the open superstring characters at low levels.

We compare the Neveu-Schwarz determinant and product for 85 weights
at ranks 1 through 4, through levels 8, 7, 6 and 5 respectively (degrees
17, 15, 13 and 11 in u). The NS tables and gap checks use the product.
Arithmetic is exact, with rational factors in the Weyl dimension formula.
"""
# Standard Library
from fractions import Fraction
from itertools import combinations, permutations, product

# First Party
from ouropen_emit import Emitter

LEVELS = 12
DEGREE = 30
# The integer spins in Fig. 1 of Daszkiewicz, Hasiewicz and Jaskolski.
FIGURE = ((1, 0, 0, 2, 3, 3, 4, 9, 15, 18, 24, 42, 64),
          (0, 1, 2, 2, 3, 7, 12, 16, 24, 41, 63, 87, 125),
          (0, 0, 0, 1, 3, 4, 6, 13, 22, 31, 48, 79, 121),
          (0, 0, 0, 0, 0, 1, 3, 4, 7, 16, 27, 40, 64),
          (0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 7, 16, 28),
          (0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 7),
          (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3))
DIAGRAMS = ((), (1,), (2,), (3,), (1, 1), (1, 1, 1), (1, 1, 1, 1), (2, 1),
            (2, 2), (3, 2), (2, 2, 1), (2, 2, 2), (3, 3, 3))


def single(top, sector):
    """Coefficients f[k][n] of x^k u^n in the one-variable product."""
    f = {(0, 0): 1}

    def times(d, s, sign):
        for (k, n), c in list(f.items()):
            if n + d <= top:
                key = (k + s, n + d)
                f[key] = f.get(key, 0) + sign * c

    def over(d, s):
        for n in range(d, top + 1):
            for k in range(-top, top + 1):
                c = f.get((k - s, n - d), 0)
                if c:
                    f[(k, n)] = f.get((k, n), 0) + c

    for m in range(1, top + 1):
        odd, even = (2 * m - 1, 2 * m) if sector == 'NS' else (m, m)
        for s in (1, -1):
            if odd <= top:
                times(odd, s, 1)
            if even <= top:
                over(even, s)
    return {
        k: [f.get((k, n), 0) for n in range(top + 1)]
        for k in range(-top, top + 1)
    }


def mul(a, b, top):
    c = [0] * (top + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(top + 1 - i):
                c[i + j] += x * b[j]
    return c


def det(rows, top):
    """Determinant of a matrix of truncated series, by minors."""
    r = len(rows)
    best = {frozenset(): [1] + [0] * top}
    for a in range(r):
        new = {}
        for cols, val in best.items():
            for b in range(r):
                if b in cols:
                    continue
                sign = (-1)**sum(1 for c in cols if c > b)
                term = mul(val, rows[a][b], top)
                key = cols | {b}
                old = new.setdefault(key, [0] * (top + 1))
                for n in range(top + 1):
                    old[n] += sign * term[n]
        best = new
    return best[frozenset(range(r))]


def by_determinant(lam, f, top, shift):
    """Weyl extraction; shift 0 for vectors, 1 for spinors."""
    r = len(lam)
    zero = [0] * (top + 1)
    rows = []
    for a in range(r):
        row = []
        for b in range(r):
            minus = f.get(lam[a] - a + b, zero)
            plus = f.get(lam[a] + 2 * r - 1 - a - b + shift, zero)
            row.append([x - y for x, y in zip(minus, plus)])
        rows.append(row)
    return det(rows, top)


def exponents(lam, size):
    """The exponents alpha~ and beta~ up to index size."""
    r = len(lam)
    el = [2 * (lam[a] + r - 1 - a) + 1 for a in range(r)]
    star = set(el) if any(lam) else set(el[:-1])
    al, be = {}, {}
    for m in range(1, size + 1):
        odd = 2 * m - 1
        al[m] = -(odd in star)
        for x in el:
            al[m] += 2 - (x + odd <= 2 * r) - (abs(x - odd) <= 2 * r)
    for k in range(1, size + 1):
        c = (r + 1 - k // 2 if k <= r else
             r - k // 2 if k <= 2 * r - 1 else 0)
        pairs = list(combinations(el, 2))
        be[k] = (2 * r - c - sum(x - y == 2 * k for x, y in pairs) -
                 sum(x + y == 2 * k for x, y in pairs) - (k in star))
    return al, be


def lead(lam):
    return sum(min(2 * a, 2 * j - 1) for a, x in enumerate(lam, 1)
               for j in range(1, x + 1))


def by_product(lam, top):
    s = [0] * (top + 1)
    if lead(lam) <= top:
        s[lead(lam)] = 1
    if not any(lam):
        s[1] = -1
    al, be = exponents(lam, top // 2 + 1)
    for m, power in al.items():
        for _ in range(power):
            for n in range(top, 2 * m - 2, -1):
                s[n] += s[n - 2 * m + 1]
    for k, power in be.items():
        for _ in range(power):
            for n in range(2 * k, top + 1):
                s[n] += s[n - 2 * k]
    return s


def levels(lam, last=LEVELS):
    return by_product(lam, 2 * last + 1)[1::2]


def weights(r, width):
    return [t for t in product(range(width, -1, -1), repeat=r)
            if all(x >= y for x, y in zip(t, t[1:]))]


def dimension(lam, half=0):
    """Weyl's dimension formula for Spin(2r+1)."""
    r = len(lam)
    rho = [2 * (r - a) - 1 for a in range(r)]
    top = [2 * x + half + y for x, y in zip(lam, rho)]
    out = Fraction(1)
    for a in range(r):
        out *= Fraction(top[a], rho[a])
        for b in range(a + 1, r):
            out *= Fraction(top[a]**2 - top[b]**2, rho[a]**2 - rho[b]**2)
    assert out.denominator == 1
    return int(out)


def gaps(ms):
    first = next(i for i, x in enumerate(ms) if x > 0)
    return first, [i - first for i in range(first, len(ms)) if ms[i] == 0]


def predicted(lam):
    r = len(lam)
    parts = [x for x in lam if x]
    if not parts:
        return [] if r in (2, 4) else [1]
    if len(parts) == 1:
        return [1] if r > 1 or parts[0] == 1 else []
    return [1] if set(parts) == {1} and len(parts) % 2 else []


def first_level(lam):
    r = len(lam)
    if not any(lam):
        return min(r, 3)
    if set(lam) == {0, 1} and sum(lam) % 2 == 0:
        return sum(lam) // 2 + 1
    return lead(lam) // 2


def states(rank, last):
    """Coefficients of prod_{n>=1} ((1+q^n)/(1-q^n))^(2r), starting at 1."""
    s = [1] + [0] * last
    for m in range(1, last + 1):
        for _ in range(2 * rank):
            for n in range(last, m - 1, -1):
                s[n] += s[n - m]
            for n in range(m, last + 1):
                s[n] += s[n - m]
    return s


def times_power(a, d, sign, e):
    """The series a times (1 + sign*u^d)^e."""
    top = len(a) - 1
    a = a[:]
    for _ in range(abs(e) if d <= top else 0):
        if e > 0:
            for n in range(top, d - 1, -1):
                a[n] += sign * a[n - d]
        else:
            for n in range(d, top + 1):
                a[n] -= sign * a[n - d]
    return a


def large_dimension(mu, top):
    """Leading term of Curtright's signed sum in the NS sector, x = u^2.

    The prefactor is his eq. (3.38), the hook products are (3.23), (3.24),
    (3.27) and (3.28). Returns the series and its lowest degree.
    """
    a = times_power([1] + [0] * top, 1, -1, 1)
    for n in range(1, top + 1):
        for d, sign, e in ((2 * n + 2, 1, 1), (2 * n + 3, -1, -n),
                           (4 * n + 4, -1, -1 - 2 * n), (4 * n + 6, -1, -n)):
            a = times_power(a, d, sign, e)
    columns = [sum(x > j for x in mu) for j in range(max(mu, default=0))]
    low = 2 * sum(s * x for s, x in enumerate(mu, 1)) - sum(
        2 * (k - j) + 1 for k, x in enumerate(mu, 1)
        for j in range(1, min(k, x) + 1))
    for i, x in enumerate(mu):
        for j in range(x):
            a = times_power(a, 2 * (x - j + columns[j] - i - 1), -1, -1)
    for i, x in enumerate(mu):
        if x > i:
            a = times_power(a, 1, 1, 1)
            for h in range(1, x - i):
                a = times_power(a, 2 * h - 1, 1, 1)
            for h in range(1, columns[i] - i):
                a = times_power(a, 2 * h + 1, 1, 1)
    return ([0] * low + a)[:top + 1], low


def double_sum(spin, top, half=0):
    """The signed double sum for d = 4 that two papers share.

    With half = 0 it is the sum in eq. (2.28) of Luest, Mekareeya,
    Schlotterer and Thomson, for the spin j = spin and q = u^2. With
    half = 1 it is the one in their eq. (2.45), for the spin j + 1/2, in
    powers of q, with the powers of q in front collected.
    """
    step = 1 if half else 2
    s = [0] * (top + 1)
    for k in range(1, top + 2):
        for m in range(top + 1):
            low = step * k * (k - 1) // 2
            low += m * (m + 1) // 2 if half else m * m
            if low > top:
                break
            for x, y, z in product((0, 1), repeat=3):
                n = low + step * k * x + (m + 1 if half else 2 * m + 1) * y
                n += step * k * (spin + m + 1 + half if z else abs(spin - m))
                if n <= top:
                    s[n] += (-1)**(k - 1 + x + y + z)
    return s


def string_sum(spin, top, half=0):
    """Eqs. (2.28) and (2.45) of Luest et al.: the double sum over (q;q)^3."""
    s = double_sum(spin, top, half)
    for m in range(1, top + 1):
        s = times_power(s, m if half else 2 * m, -1, -3)
    return s


def four_dimensions(spin, top):
    """NS sum of Daszkiewicz, Hasiewicz and Jaskolski for d = 4, t = u^2.

    As printed, the sums over the spin and over m start at 1 in the NS
    sector. Here both start at 0. With this choice the sum reproduces the
    integer spins in Fig. 1 of that paper, as main() checks.
    """
    s = double_sum(spin, top)
    for m in range(1, top + 1):
        s = times_power(times_power(s, 2 * m, -1, -4), 2 * m - 1, 1, 1)
    return s


def main():
    out = Emitter()
    # The product formula against the determinant from the definition.
    count = 0
    for r, width, last in ((1, 8, 8), (2, 5, 7), (3, 3, 6), (4, 3, 5)):
        top = 2 * last + 1
        f = single(top, 'NS')
        for lam in weights(r, width):
            a, b = by_determinant(lam, f, top, 0), by_product(lam, top)
            assert a == b, (lam, a, b)
            count += 1
    out.check('determinant equals product', count > 0)
    out.emit('checked', count)

    # Earlier formulas: the leading term for large dimension, and the double
    # sums in four dimensions, without and with a longitudinal factor.
    ranks = 6
    for mu in DIAGRAMS:
        term, low = large_dimension(mu, DEGREE)
        for r in range(max(1, len(mu)), ranks + 1):
            ours = by_product(mu + (0,) * (r - len(mu)), DEGREE)
            apart = next(n for n in range(DEGREE + 1) if term[n] != ours[n])
            assert apart == low + 2 * (r - len(mu)) + 1, (mu, r, apart)
    out.check('leading term for large dimension', True)
    out.emit('cudiagrams', len(DIAGRAMS))
    out.emit('curank', ranks)
    out.emit('cmpdegree', DEGREE,
             note='input_param: degree in u for the two comparisons')
    spins = len(FIGURE) - 1
    f = single(DEGREE, 'R')
    for spin in range(spins + 1):
        ours = by_product((spin,), DEGREE)
        assert ours == string_sum(spin, DEGREE), spin
        assert (by_determinant((spin,), f, DEGREE, 1) ==
                string_sum(spin, DEGREE, 1)), spin
        assert four_dimensions(spin, 12) == list(FIGURE[spin]), spin
        for m in range(1, DEGREE + 1):
            ours = times_power(ours, 2 * m - 1, 1, 1)
            ours = times_power(ours, 2 * m, -1, -1)
        assert ours == four_dimensions(spin, DEGREE), spin
    out.check('double sums in four dimensions', True)
    out.emit('dspin', spins)

    # Gap sets and first levels in a window.
    for r, width in ((1, 20), (2, 7), (3, 4), (4, 3), (5, 2), (6, 1), (7, 1),
                     (8, 1), (9, 1)):
        for lam in weights(r, width):
            seq = levels(lam, lead(lam) // 2 + 14)
            first, holes = gaps(seq)
            assert holes == predicted(lam), (lam, holes)
            assert first == first_level(lam), (lam, first)
            assert all(y >= x for x, y in zip(seq, seq[2:])), lam
            if len({x for x in lam if x}) > 1:
                assert seq == sorted(seq), lam
    out.check('gap sets, first levels and two-step growth', True)

    # Critical dimension: dimensions of whole levels.
    last = 4
    total = [8 * x for x in states(4, last)]
    everything = weights(4, last + 1)
    ns = {lam: levels(lam, last) for lam in everything}
    for n in range(last + 1):
        assert total[n] == sum(ns[t][n] * dimension(t) for t in everything)
    g = single(last, 'R')
    ramond = {}
    for lam in everything:
        twice = by_determinant(lam, g, last, 1)
        assert all(x % 2 == 0 for x in twice[1:])
        ramond[lam] = [x // 2 for x in twice]
        assert ramond[lam][1:] == sorted(ramond[lam][1:]), lam
    for n in range(1, last + 1):
        assert total[n] == sum(
            ramond[t][n] * dimension(t, 1) for t in everything)
    out.check('both sectors fill every level through the fourth', True)
    for n in range(1, last + 1):
        out.emit(f'states{n}', total[n])
    second = sorted((t for t in everything if ns[t][2]), key=dimension)
    out.emit('secondKinds', len(second))

    # Table of the critical dimension.
    out.emit('dimtwo', dimension((2, 0, 0, 0)))
    out.emit('dimform', dimension((1, 1, 1, 0)))
    names = {'(1)': (1, 0, 0, 0), '(2)': (2, 0, 0, 0), '(3)': (3, 0, 0, 0),
             '(1,1,1)': (1, 1, 1, 0), '0': (0, 0, 0, 0),
             '(1,1)': (1, 1, 0, 0), '(2,1)': (2, 1, 0, 0)}
    out.emit_table('ten', '\n'.join(
        ' & '.join(f'${x}$' for x in (name, *levels(lam, 6))) + r'\\'
        for name, lam in names.items()))

    # The scalar in all ranks.
    rows = []
    for r in range(1, 11):
        row = levels((0,) * r, 8)
        al, be = exponents((0,) * r, 8)
        for k in range(2, 8):
            assert al[k] <= be[k] <= al[k + 1]
        a = ','.join(str(al[k]) for k in range(2, 6))
        b = ','.join(str(be[k]) for k in range(2, 5))
        cells = [a, b, *row[1:5]]
        if r <= 5:
            size = (r, 2 * r + 2) if r < 5 else (r'\ge5', r'\ge12')
            rows.append(' & '.join(f'${x}$' for x in (*size, *cells)) +
                        r'\\')
            fifth = cells
        else:
            assert cells == fifth
        if r >= 7:
            assert row[5:7] == [3, 2]
    out.emit_table('scalar', '\n'.join(rows))
    out.emit('scalarfive', row[5])
    out.emit('scalarsix', row[6])
    out.save()


if __name__ == '__main__':
    main()
