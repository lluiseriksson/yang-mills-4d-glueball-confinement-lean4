#!/usr/bin/env python3
"""Rational certificates and independent finite checks for the Wilson sequel."""
import ast
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def audit(source):
    nodes = tuple(ast.walk(ast.parse(source)))
    literals = sum(isinstance(x, ast.Constant) and
                   type(x.value).__name__ in {'float', 'complex'} for x in nodes)
    divisions = sum(isinstance(x, ast.Div) for x in nodes)
    calls = sum(isinstance(x, ast.Call) and
                (getattr(x.func, 'id', '') in {'float', 'complex'} or
                 getattr(x.func, 'attr', '') in {'float', 'complex', 'from_float'})
                for x in nodes)
    return literals, divisions, calls


def log_interval(x, n):
    """For x>1 sum 2 atanh(t), bounding the omitted terms by a geometric series."""
    require(type(x) in (Q, int) and x > 1 and type(n) is int and n > 0, 'log domain')
    t = Q(x-1, x+1)
    lo = 2*sum(Q(t**(2*j+1), 2*j+1) for j in range(n))
    return lo, lo + Q(2*t**(2*n+1), (2*n+1)*(1-t*t))


def constants():
    factor = Q(393, 392)
    b0, b1 = [Q(t, 4) for t in log_interval(factor, 5)]
    l0, l1 = log_interval(2, 3)
    require(0 < b0 < b1 < Q(1, 1568), 'window')
    require(Q(600, 867) < l0 < l1 < 1, 'log two')
    require(Q(6, l0) < Q(867, 100) < 9, 'q coefficient')
    require(Q(867, 100*1568) < Q(1, 180), 'area')
    # From the fourth term onward, successive term ratios are at most 1/5.
    e_upper = sum(Q(1, factorial(j)) for j in range(4)) + Q(5, 4*factorial(4))
    require(e_upper < Q(11, 4) and Q(11, 4)**5 < 180, 'sigma')
    require(1-78*b1 > Q(9, 10) and Q(9, 180) == Q(1, 20), 'seed')
    require(Q(26, 25)*Q(867, 100)**2*Q(1, 1568) < Q(1, 20), 'width one')
    require(2*(2+12*8) == 196 and 196*(factor-1) == Q(1, 2), 'temporal load')
    require(18*(factor-1) < 1, 'single-link comparison')
    require(196*4*factor == 786 and 786*20 <= 2**14, 'tension loss')
    require(Q(1-12*b1, 18) >= Q(1, 21), 'variance')
    for R in range(10):
        b = min(b0, Q(1, 18*180**R))
        require(2*(9*b)**(R+1) == 18*b*180**R*Q(b, 20)**R <= Q(b, 20)**R,
                'SU(3) strip')
    return b0, b1


def trace_sample():
    """Trace of det-one signed 3 by 3 permutations times cube roots of unity."""
    values = []
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        for v in product((-1, 1), repeat=3):
            if v[0]*v[1]*v[2] == sign:
                z = sum(v[i] for i in range(3) if p[i] == i)
                values.extend(Q(z*a, 6) for a in (2, -1, -1))
    require(len(values) == 72 and sum(values) == 0, 'trace sample')
    require(Q(sum(x*x for x in values), len(values)) == Q(1, 18), 'real second moment')
    for partial in (Q(-3, 5), 0, Q(7, 4)):
        require(Q(sum((partial+x)**2 for x in values), len(values)) ==
                partial**2 + Q(1, 18), 'opposite-link integration')
    return values


def multiply(x, y):
    """Unit quaternions model SU(2). Their scalar part is half the trace."""
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def star(q):
    return (q[0], -q[1], -q[2], -q[3])


ONE = (1, 0, 0, 0)
UNITS = (ONE, (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
         (Q(3, 5), Q(4, 5), 0, 0), (Q(1, 2),)*4)


def chain(seq):
    return reduce(multiply, seq, ONE)


def transporter(N, R, T):
    """Traverse four sides directly. Compare with the top slice in temporal gauge."""
    require(all(type(i) is int for i in (N, R, T)) and N >= 2 and min(R, T) >= 0, 'geometry')

    def link(x, t, temporal):
        return UNITS[(3*(x % N) + 2*t + (1 + x % N)*temporal + 1) % len(UNITS)]

    def frame(x):
        return chain(link(x, t, 1) for t in range(T))

    bottom = chain(link(x, 0, 0) for x in range(R))
    direct = chain([bottom, *(link(R, t, 1) for t in range(T)),
                    *(star(link(x, T, 0)) for x in reversed(range(R))),
                    *(star(link(0, t, 1)) for t in reversed(range(T)))])
    top = chain(chain([frame(x), link(x, T, 0), star(frame(x+1))]) for x in range(R))
    require(direct == multiply(bottom, star(top)), 'transport order')
    require(direct[0] == sum(a*b for a, b in zip(bottom, top)), 'entry pairing')
    require(multiply(direct, star(direct)) == ONE, 'unitarity')
    if not R*T:
        require(direct == ONE, 'collapsed word')
    return direct


def delta(u, n, j):
    return sum((-1)**i * comb(j, i) * u(n+i) for i in range(j+1))


def form(u, n, coeff):
    return sum(a*b*u(n+i+j) for i, a in enumerate(coeff)
               for j, b in enumerate(coeff))


def moment_checks(atoms):
    """Finite positive measures. Test both sides of the reflected identities."""
    require(atoms and all(type(y) in (int, Q) for atom in atoms for y in atom),
            'rational atoms')
    require(all(0 < x <= 1 and w > 0 for x, w in atoms), 'positive support')
    edge = max(x for x, _ in atoms)
    weight = sum(w for x, w in atoms if x == edge)

    @lru_cache(None)
    def u(t):
        return sum(w*x**t for x, w in atoms)

    for n in range(11):
        ratio = Q(u(n+1), u(n))
        require(0 < Q(u(1), u(0)) <= ratio <= Q(u(n+2), u(n+1)) <= edge, 'ratios')
        require(u(0)*Q(u(1), u(0))**n <= u(n) <= u(0)*edge**n, 'envelope')
        require(weight <= Q(u(n+1), edge**(n+1)) <= Q(u(n), edge**n), 'atom bound')
        # Residual squared on the normalized nth time translate.
        error = Q(u(2*n+2)-2*edge*u(2*n+1), u(2*n)) + edge**2
        require(0 <= error <= 2*edge*(edge-Q(u(2*n+1), u(2*n))), 'edge residual')
        for m in range(5):
            v = delta(u, n, m)
            require((1-edge)**m*u(n) <= v <= u(n), 'difference')
            require(v == sum(w*x**n*(1-x)**m for x, w in atoms), 'binomial identity')
            for c in ((1, -2, 1), (2, 0, -3, 1), (1, -1), (0,)):
                left = form(lambda t: delta(u, t, m), n, c)
                right = sum(w*x**n*(1-x)**m*sum(a*x**i for i, a in enumerate(c))**2
                            for x, w in atoms)
                require(left == right >= 0, 'shifted Hankel form')
    return edge, weight


def continuous_edge(n):
    """Probability uniform on [0,1/2]. The mass at the edge is zero."""
    require(type(n) is int and n >= 0, 'moment order')
    return Q(1, (n+1)*2**n)


def no_atom():
    u = continuous_edge
    for n in (0, 1, 2, 7, 16, 63, 512):
        require(2**n*u(n) == Q(1, n+1), 'no critical lower constant')
        require(Q(u(n+1), u(n)) == Q(n+1, 2*(n+2)) < Q(1, 2), 'continuous edge')
        require(form(u, n, (1, -2, 1)) > 0, 'continuous shifted form')


def four_loop(w, R, T):
    """Return exp(-chi), using the smaller lengths R,T."""
    return Q(w(R+1, T+1)*w(R, T), w(R+1, T)*w(R, T+1))


def rectangle_checks():
    # A two-atom toy model. No claim that these are Wilson field data.
    a, q = Q(1, 360), Q(1, 180)

    @lru_cache(None)
    def w(R, T):
        return Q(a**(R*T)+2*q**(R*T), 3)

    def ratio(R, T):
        return Q(w(R, T+1), w(R, T))

    p = w(1, 1)
    for T in range(9):
        strip = Q(1)
        for R in range(9):
            require(0 < p**(R*T) <= w(R, T) <= q**(R*T), 'area sandwich')
            require(p**R <= ratio(R, T) <= ratio(R, T+1) <= q**R, 'estimator order')
            require(w(R, T) <= ratio(R, T)**T, 'last slope versus average')
            z = four_loop(w, R, T)
            require(z == four_loop(w, T, R) == Q(ratio(R+1, T), ratio(R, T)), 'Creutz sign')
            require(z <= Q(q**(R+1), p**R), 'finite criterion')
            require(z*ratio(R, T) <= q*q**R, 'force error')
            strip *= z
            require(strip == ratio(R+1, T) <= q**(R+1), 'prefix including width zero')
    return w


def main():
    report = audit(Path(__file__).read_text(encoding='utf-8'))
    require(report == (0, 0, 0), 'AST audit')
    constants()
    trace_sample()
    for N, R, T in product((2, 3, 5), range(8), range(6)):
        transporter(N, R, T)
    moment_checks([(Q(1, 7), Q(3, 10)), (Q(1, 2), Q(1, 5)), (Q(1, 3), Q(1, 21))])
    no_atom()
    rectangle_checks()
    print('AST=(' + ','.join(map(str, report)) + ')')
    print('PASS rational bounds, finite trace average, 144 paths, moments, edges and Creutz checks')


if __name__ == '__main__':
    main()
