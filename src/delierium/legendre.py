"""Equations y'' = A x**a y**b y'**l (y - x y')**s (handbook 2.6.3; #276) by Legendre's
transformation X = y', Y = y - x y' with Y' = -x, Y'' = -1/y'': it gives an equation of the
same form, as do the swap x <-> y and x = 1/t, y = w/t. Where s = 0 it is a generalized
Emden-Fowler equation (emden_fowler); its curves are mapped back with their slope."""

from collections import deque
from collections.abc import Callable, Iterator
from typing import NamedTuple

from sympy import Expr, S, Symbol, cancel, powsimp

from delierium.emden_fowler import (
    emden_fowler_path,
    emden_fowler_slope_curves,
)
from delierium.linear_factor import LinearFactor
from delierium.ode_classes import Curve

__all__ = ["legendre_curves"]


class LegendreForm(NamedTuple):
    """y'' = A x**a y**b y'**l (y - x y')**s."""

    A: Expr
    a: Expr
    b: Expr
    l: Expr
    s: Expr


# a point of a curve: x, y, y'
type Contact = tuple[Expr, Expr, Expr]


def _swap(p: LegendreForm) -> LegendreForm:
    """x <-> y: y - x y' = -(X - Y X')/X' in x = Y, y = X."""
    A, a, b, l, s = p
    return LegendreForm(-A * (-1) ** s, b, a, cancel(3 - l - s), s)


def _projective(p: LegendreForm) -> LegendreForm:
    """x = 1/t, y = w/t: y' = w - t w', y - x y' = w'."""
    A, a, b, l, s = p
    return LegendreForm(A, cancel(-3 - a - b), b, s, l)


def _legendre(p: LegendreForm) -> LegendreForm:
    """X = y', Y = y - x y': x = -Y', y = Y - X Y'."""
    A, a, b, l, s = p
    return LegendreForm(-((-1) ** -a) / A, -l, -s, -a, -b)


# each with the contact transformation from its image back
_MAPS: dict[
    str, tuple[Callable[[LegendreForm], LegendreForm], Callable[[Expr, Expr, Expr], Contact]]
] = {
    "swap": (_swap, lambda x, y, p: (y, x, 1 / p)),
    "projective": (_projective, lambda x, y, p: (1 / x, y / x, y - x * p)),
    "legendre": (_legendre, lambda x, y, p: (-p, y - x * p, x)),
}


def _emden_fowler_images(form: LegendreForm) -> Iterator[tuple[list[str], LegendreForm]]:
    """The chains of transformations to equations with s = 0, by length.

    >>> A = Symbol("A")
    >>> form = LegendreForm(A, S(-2), S(-2), S.Zero, S.One)
    >>> [(names, tuple(image)) for names, image in _emden_fowler_images(form)][0]
    (['projective'], (A, 1, -2, 1, 0))
    """
    queue: deque[tuple[list[str], LegendreForm]] = deque([([], form)])
    seen = {form[1:]}
    while queue:
        names, current = queue.popleft()
        if current.s == 0:
            yield names, current
        for name, (step, _) in _MAPS.items():
            image = step(current)
            if image[1:] not in seen:
                seen.add(image[1:])
                queue.append(([*names, name], image))


def legendre_curves(
    factor: LinearFactor, constants: tuple[Symbol, Symbol]
) -> Iterator[list[Curve]]:
    """For each Emden-Fowler equation linked to the equation the curves (t, x, y) of its
    solutions mapped back, for k = -1. The powers hold on one branch: to be checked.

    >>> A, C1, C2 = Symbol("A"), Symbol("C1"), Symbol("C2")
    >>> form = LinearFactor(A, S(-1), S(-1), S.Zero, S(-1))
    >>> len(next(legendre_curves(form, (C1, C2))))
    4
    """
    _, N, M, l, k = factor
    if k != -1 or (M, l) == (1, 0) or (N, l) == (1, 2):
        # the last two: linear in y or x
        return
    form = LegendreForm(factor.A, N - 1, M - 1, l, S.One)
    for names, (A, a, b, l, _) in _emden_fowler_images(form):
        if "legendre" not in names and 0 in (a, b):
            # by a point transformation: its symmetries give shorter solutions
            return
        parameters = (A, a, b, l)
        curves = []
        for t, x, y, p in emden_fowler_slope_curves(
            parameters, emden_fowler_path(parameters), constants
        ):
            for name in reversed(names):
                x, y, p = (powsimp(e) for e in _MAPS[name][1](x, y, p))
            curves.append((t, x, y))
        if curves:
            yield curves
