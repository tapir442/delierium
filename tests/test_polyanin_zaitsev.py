"""integrate_ode on the equations of Polyanin-Zaitsev (#216). Only the
equations listed in polyanin_zaitsev/verified.txt run: those whose solutions
benchmarks/integrate_polyanin_zaitsev.py verified. The others are gaps, listed
in BENCHMARK.md. Every solution is checked by the residual of the ODE, so a
transcription error cannot make a test pass; for 2 y' y^(3) - 3 y''**2 = ... with
y'**(5/2) on one of the two roots (test_by_linear.holds)."""

import pytest
from sympy import ode_order

from delierium import integrate_ode

from .polyanin_zaitsev import HERE, equations, x, y
from .test_by_linear import holds, schwarzian
from .test_integration import constants, residual

pytestmark = pytest.mark.slow

VERIFIED = (HERE / "verified.txt").read_text(encoding="utf-8").split()
BY_NUMBER = {e.number: e for e in equations()}


def test_numbers_are_unique():
    assert len(BY_NUMBER) == len(equations())


def test_verified_are_known():
    assert set(VERIFIED) <= set(BY_NUMBER)


@pytest.mark.parametrize("number", VERIFIED)
def test_integrate_ode(number):
    ode = BY_NUMBER[number].parsed()
    order = ode_order(ode, y)
    solutions = integrate_ode(ode, y, x)
    assert solutions
    for s in solutions:
        assert len(constants(s)) == order, s
        if schwarzian(ode):
            assert holds(ode, s), s
        else:
            assert residual(ode, s, order), s


@pytest.mark.parametrize("number", ["3.2.4.173", "3.5.3.45", "3.5.5.23", "3.5.5.24"])
def test_not_solved(number):
    """NotImplementedError, no error of SymPy or of the coefficient field (#276)."""
    with pytest.raises(NotImplementedError):
        integrate_ode(BY_NUMBER[number].parsed(), y, x)
