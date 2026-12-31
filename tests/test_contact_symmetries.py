"""Contact symmetries of ODEs of order 3 and higher (#157)."""

import pytest
from sympy import Function, Rational, cancel, exp, simplify, symbols

from delierium import contact_symmetries, lie_symmetries

x, p, y0, y2, y3, y4, a = symbols("x p y y2 y3 y4 a")
y = Function("y")(x)
d1, d2, d3 = (y.diff(x, k) for k in (1, 2, 3))


def is_symmetry(ode, W):
    """The prolonged vector field of W applied to y^(n) - f, on the solutions:
    zeta_(k+1) = D zeta_k - y^(k+1) D xi, without the module's linearization."""
    order = max(k for k in (3, 4) if ode.has(y.diff(x, k)))
    jet = [y0, p, y2, y3, y4]
    plain = {y.diff(x, k): jet[k] for k in range(order, 0, -1)}
    e = ode.xreplace(plain).subs(y, y0)
    f = cancel(jet[order] - e / e.diff(jet[order]))
    assert not f.has(jet[order])

    def total(g, last):
        following = [*jet[1:last], jet[last] if last < order else f]
        return g.diff(x) + sum(g.diff(q) * n for q, n in zip(jet, following, strict=False))

    xi, eta = -W.diff(p), W - p * W.diff(p)
    zeta = [eta, W.diff(x) + p * W.diff(y0)]
    for k in range(1, order):
        after = jet[k + 1] if k + 1 < order else f
        zeta.append(total(zeta[-1], order) - after * total(xi, order))
    g = jet[order] - f
    applied = xi * g.diff(x) + sum(z * g.diff(q) for z, q in zip(zeta, jet, strict=False))
    return simplify(applied) == 0


@pytest.mark.parametrize(
    "ode, dimension, contact",
    [
        (d3, 10, 3),
        # y''' = 0 by Legendre's transformation; the Schwarzian; circles
        (2 * d1 * d3 - 3 * d2**2, 10, 4),
        (d3 * (1 + d1**2) - 3 * d1 * d2**2, 10, 4),
        (d3 - d2**2, 5, 1),
        (d3 - y, 5, 0),
        (d3 + y * d2, 2, 0),
        (y.diff(x, 4), 8, 0),
    ],
)
def test_dimension_and_generators(ode, dimension, contact):
    s = contact_symmetries(ode, y, x)
    assert s.dimension == dimension
    generators = s.generators()
    assert len(generators) == dimension
    assert all(is_symmetry(ode, W) and s.verify(W) for W in generators)
    points = [W for W in generators if s.is_point_symmetry(W)]
    assert dimension - len(points) == contact
    assert len(points) == lie_symmetries(ode, y, x).dimension


def test_wrong_characteristics():
    s = contact_symmetries(d3 - d2**2, y, x)
    for W in (exp(p), p**2, y0, x * p):
        assert not s.verify(W)
        assert not is_symmetry(s.equation, W)


def test_algebra_of_circles():
    # so(3, 2), the conformal algebra acting on circles
    algebra = contact_symmetries(d3 * (1 + d1**2) - 3 * d1 * d2**2, y, x).algebra()
    assert algebra.is_semisimple()


def test_fractional_power():
    s = contact_symmetries(d3 - a * d2 ** Rational(3, 2), y, x)
    assert s.generators()
    assert all(is_symmetry(s.equation, W) for W in s.generators())


def test_the_name_p_may_be_taken():
    s = contact_symmetries(d3 - p * y, y, x)
    assert s.coordinates[2] != p
    assert s.dimension == 5


def test_order_two_has_infinitely_many():
    with pytest.raises(ValueError, match="order 3"):
        contact_symmetries(d2, y, x)
