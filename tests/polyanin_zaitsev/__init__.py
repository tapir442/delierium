"""The ordinary differential equations of A. D. Polyanin, V. F. Zaitsev,
*Handbook of Exact Solutions for Ordinary Differential Equations* (2nd ed.,
Chapman & Hall/CRC, 2003), as a test set for integrate_ode (#216).

One file per chapter (ch1.txt ... ch5.txt), one equation per line:

    section|number|page|equation

The equation is a SymPy string in x and y = y(x): y1 ... y7 are the
derivatives, Dy(k) is the derivative of a symbolic order k (chapter 5),
f, g, h, F, G are arbitrary functions, Greek parameters are written al, be, ga,
de, lam, mu, nu, sg. The page is that of the PDF edition (the printed one is about 22 less;
empty for entries generated from a table of the book). Lines starting with # are equations
without a SymPy form (Jacobi and Weierstrass functions, operators). Errata of
the book are listed in errata.txt; verified.txt: the equations that
integrate_ode solves, partial.txt: those of section 2.9 reduced to an equation
of first order (partial=True), lowered.txt: those of order 3 to 6 reduced by one
order (partial=True), integrated.txt: those of order 3 to 6 with first
integrals, by_linear.txt: those of section 3.4 and 3.5 that linear equations of
second order would solve, by_derivative.txt: those whose derivative is linear,
lambda.txt: those of section 2.2, 2.6, 2.8 and 2.9 not solved, reduced by a
lambda-symmetry (partial=True),
lowered_at_order.txt and integrated_at_order.txt: as lowered.txt and
integrated.txt, those of symbolic order at one order (Equation.at_order).
"""

import re
from dataclasses import dataclass
from functools import cache
from pathlib import Path

from sympy import Derivative, Expr, Function, Sum, Symbol, sympify

HERE = Path(__file__).parent
CHAPTERS = ("ch1.txt", "ch2.txt", "ch3.txt", "ch4.txt", "ch5.txt")

x = Symbol("x")
y = Function("y")(x)

_LOCALS = {
    "x": x,
    "y": y,
    **{f"y{k}": y.diff(x, k) for k in range(1, 8)},
    **{name: Function(name) for name in ("f", "g", "h", "F", "G")},
    "Dy": lambda k: Derivative(y, (x, k)),
    "Sum": Sum,
}


@dataclass(frozen=True)
class Equation:
    """An equation of the handbook: number (section and number, e.g.
    2.1.2.142), page of the PDF (None for generated entries) and the equation
    as written in the chapter file."""

    number: str
    page: int | None
    text: str

    @property
    def section(self) -> str:
        return self.number.rsplit(".", 1)[0]

    @property
    def symbolic_order(self) -> bool:
        """A derivative of symbolic order: not an ODE for integrate_ode."""
        return "Dy(" in self.text

    def parsed(self) -> Expr:
        """The equation as an expression = 0."""
        if "=" in self.text:
            lhs, rhs = self.text.split("=")
            return sympify(lhs, locals=_LOCALS) - sympify(rhs, locals=_LOCALS)
        return sympify(self.text, locals=_LOCALS)

    def at_order(self) -> Expr:
        """An equation of symbolic order with n = 5, or 2n = 6, or 2n + 1 = 5;
        a second order m or k, or bound m of a sum, is 2, exponents M(1), ... are symbols."""
        n = 3 if "Dy(2*n)" in self.text else 2 if "2*n + 1" in self.text else 5
        text = re.sub(r"\bn\b", str(n), self.text)
        text = re.sub(r"\bM\((\d+)\)", r"m\1", text)
        if re.search(r"Dy\([mk]|, m\)\)", text):
            text = re.sub(r"\b[mk]\b", "2", text)
        return Equation(self.number, self.page, text).parsed().doit()


@cache
def equations() -> tuple[Equation, ...]:
    """All equations of the handbook, in the order of the book."""
    result = []
    for chapter in CHAPTERS:
        for line in (HERE / chapter).read_text(encoding="utf-8").splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            section, number, page, text = line.split("|")
            result.append(Equation(f"{section}.{number}", int(page) if page else None, text))
    return tuple(result)
