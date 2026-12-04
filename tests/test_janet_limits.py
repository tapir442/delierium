"""Limits and progress of JanetBasis (#20)."""

import pytest
from sympy import Function, Symbol, symbols

from delierium import JanetBasis, LieSymmetries, LimitExceededError, Progress
from delierium.infinitesimals import determining_janet_basis


def test_progress_reports_every_pass():
    x, y = symbols("x y")
    z = Function("z")(x, y)
    seen: list[Progress] = []
    basis = JanetBasis([z.diff(x) - y * z, z.diff(y) - x * z], [z], [x, y], progress=seen.append)
    assert basis.rank() == 1
    assert [p.passes for p in seen] == list(range(1, len(seen) + 1))
    assert all(p.size > 0 for p in seen)


def test_max_order_stops_with_progress():
    x = Symbol("x")
    y = Function("y")(x)
    with pytest.raises(LimitExceededError) as error:
        determining_janet_basis(y.diff(x, 3) + y * y.diff(x, 2), y, x, max_order=1)
    assert error.value.limit == "max_order"
    assert error.value.progress.order > 1


def test_timeout_stops_and_limits_do_not_stay():
    x = Symbol("x")
    y = Function("y")(x)
    with pytest.raises(LimitExceededError) as error:
        LieSymmetries(y.diff(x, 3) + y * y.diff(x, 2), y, x, timeout=0).janet_basis.rank()
    assert error.value.limit == "timeout"
    basis = determining_janet_basis(y.diff(x, 3) + y * y.diff(x, 2), y, x, timeout=60)
    assert basis.rank() == 2
    # the limits apply only while the basis is computed
    assert basis.context.limits is None


def test_no_limits_same_basis():
    x = Symbol("x")
    y = Function("y")(x)
    ode = y.diff(x, 2) - y.diff(x) ** 2 / y
    assert determining_janet_basis(ode, y, x, timeout=60, max_order=10).S == (
        determining_janet_basis(ode, y, x).S
    )
