from fractions import Fraction as Q
from pathlib import Path
import pytest

import verify_zero_float as z


def test_ast_audit():
    assert z.audit(Path(z.__file__).read_text()) == (0, 0, 0)
    assert z.audit('a=1.5\nb=2j\nc=1/2\nd=float(a)\ne=Q.from_float(a)') == (2, 1, 2)
    assert z.audit('x=Q(3,5)\nx /= 3') == (0, 1, 0)


@pytest.mark.parametrize('x,n', [(0, 3), (1, 2), (-1, 4), (2, 0), (2, -3), (True, 1)])
def test_bad_series(x, n):
    with pytest.raises(AssertionError, match='log domain'):
        z.log_interval(x, n)


@pytest.mark.parametrize('x', [2, Q(393, 392), Q(3, 2)])
def test_series_nested(x):
    a, b = z.log_interval(x, 2)
    c, d = z.log_interval(x, 7)
    assert 0 < a < c < d < b


def test_endpoint_certificates():
    lo, hi = z.constants()
    assert Q(1, 1571) < lo < hi < Q(1, 1568)
    assert Q(26, 25)*Q(867, 100)**2*hi <= Q(1, 20)
    # Rounding q/beta up too early would lose the width-one result.
    assert Q(26, 25)*9**2*lo > Q(1, 20)


def test_trace_average():
    values = z.trace_sample()
    assert min(values) < 0 and max(values) == 1
    assert sum(values) == 0
    assert sum(x*x for x in values) == 4


def test_matrix_order_matters():
    i, j, k = z.UNITS[1:4]
    assert z.multiply(i, j) == k
    assert z.multiply(j, i) == z.star(k)
    assert z.chain([i, j, z.star(i), z.star(j)]) == (-1, 0, 0, 0)


@pytest.mark.parametrize('N', [2, 3, 5])
def test_wrapped_and_degenerate(N):
    assert z.transporter(N, 0, 5) == z.transporter(N, 4, 0) == z.ONE
    paths = {z.transporter(N, r, t) for r in range(1, 8) for t in range(1, 5)}
    assert len(paths) > 4


@pytest.mark.parametrize('N,R,T', [(1, 4, 3), (2, -1, 3), (3, 0, -1)])
def test_invalid_geometry(N, R, T):
    with pytest.raises(AssertionError, match='geometry'):
        z.transporter(N, R, T)


def test_atom_and_multiplicity():
    edge = Q(1, 2)
    assert z.moment_checks([(edge, Q(1, 5)), (Q(1, 3), 1), (edge, Q(1, 4))]) == (edge, Q(9, 20))
    assert z.moment_checks([(1, 1)]) == (1, 1)


@pytest.mark.parametrize('atoms', [[], [(0, 1)], [(2, 1)], [(1, -1)], [(1, 0)]])
def test_invalid_channel(atoms):
    with pytest.raises(AssertionError):
        z.moment_checks(atoms)


def test_continuous_edge_has_no_critical_floor():
    z.no_atom()
    u = z.continuous_edge
    assert u(0) == 1 and u(1) == Q(1, 4)
    for k in (3, 8, 41):
        assert u(k)*2**k < Q(1, k)


def test_shift_one_excludes_a_negative_atom():
    def signed_support(n):
        return Q(1, 2)**n + Q(-1, 4)**n
    assert all(signed_support(n) > 0 for n in range(8))
    # A polynomial vanishing at the positive atom detects the negative one.
    assert z.form(signed_support, 0, (1, -2)) > 0
    assert z.form(signed_support, 1, (1, -2)) < 0


def test_strip_and_orientation():
    w = z.rectangle_checks()
    q = Q(1, 180)
    for R, T in ((0, 0), (1, 1), (2, 3), (7, 3)):
        assert z.four_loop(lambda r, t: q**(r*t), R, T) == q
        assert z.four_loop(w, R, T) > 0
    assert z.four_loop(w, 1, 1) <= Q(25, 26)
