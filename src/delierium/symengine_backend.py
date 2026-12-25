"""SymEngine for the expensive generic operations (optional extra ``fast``).

The SymPy expression is converted to SymEngine, the operation done there and
the result converted back. Dummy symbols and symbols with assumptions are mapped
to plain symbols and back, because SymEngine keeps neither their identity nor
their assumptions. Without
SymEngine, with ``DELIERIUM_SYMENGINE=0`` or where an expression cannot be
converted, the functions return None and the callers use SymPy.
"""

from __future__ import annotations

import os
from typing import Any

from sympy import Derivative, Dummy, Expr, Symbol, sympify
from sympy.core.sympify import SympifyError

try:
    import symengine
except ImportError:  # optional
    symengine = None

__all__ = ["available", "in_symengine", "substituted"]


def available() -> bool:
    """Whether SymEngine is installed and not switched off.

    >>> isinstance(available(), bool)
    True
    """
    return symengine is not None and os.environ.get("DELIERIUM_SYMENGINE", "1") != "0"


def _plain(e: Expr, names: dict[Symbol, Symbol]) -> Expr:
    """e with the dummies and the symbols with assumptions as plain symbols,
    those of names, which gets the new ones.

    >>> from sympy import symbols
    >>> x, p = symbols("x"), symbols("x", positive=True)
    >>> _plain(x + p, {})
    _se_dummy_0 + x
    """
    for s in e.atoms(Symbol):
        if s not in names and (isinstance(s, Dummy) or s != Symbol(s.name)):
            names[s] = Symbol(f"_se_dummy_{len(names)}")
    return e.xreplace(names)


def in_symengine(e: Expr, operation: str) -> Expr | None:
    """e expanded (operation "expand") or its numerator (operation
    "numerator", of e as one fraction, expanded) computed in SymEngine; None
    without SymEngine or where it cannot convert e.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> in_symengine((x + y) ** 2, "expand") in (None, x**2 + 2 * x * y + y**2)
    True
    """
    if not available():
        return None
    names: dict[Symbol, Symbol] = {}
    try:
        se_e: Any = symengine.sympify(_plain(e, names))
        if operation == "expand":
            result = symengine.expand(se_e)
        else:
            result = symengine.expand(se_e.as_numer_denom()[0])
        return sympify(result).xreplace({v: s for s, v in names.items()})
    except (RuntimeError, TypeError, ValueError, OverflowError, NotImplementedError, SympifyError):
        return None


def substituted(e: Expr, components: dict[Expr, Expr], derivatives: dict[Any, Any]) -> Expr | None:
    """solve._substituted in SymEngine: the components and their derivatives
    converted, differentiated and e expanded there, converted back once;
    None where SymEngine cannot convert (the SymPy path then)."""
    names = derivatives.setdefault("names", {})
    try:
        if "symengine" not in derivatives:
            derivatives["symengine"] = {
                symengine.sympify(_plain(f, names)): symengine.sympify(_plain(c, names))
                for f, c in components.items()
            }
        se_components = derivatives["symengine"]
        replacements = {}
        for d in e.atoms(Derivative):
            if d.expr not in components:
                return None
            key = ("symengine", d)
            if key not in derivatives:
                c = se_components[symengine.sympify(_plain(d.expr, names))]
                for v, n in d.variable_count:
                    c = c.diff(symengine.sympify(_plain(v, names)), int(n))
                derivatives[key] = c
            replacements[symengine.sympify(_plain(d, names))] = derivatives[key]
        se_e = symengine.sympify(_plain(e, names)).xreplace(replacements).xreplace(se_components)
        result = sympify(symengine.expand(se_e))
        return result.xreplace({v: s for s, v in names.items()})
    except (RuntimeError, TypeError, ValueError, OverflowError, NotImplementedError, SympifyError):
        return None
