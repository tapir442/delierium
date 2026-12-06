"""Pictures of Lie point symmetries and Janet bases.

Needs matplotlib (``pip install delierium[plot]``); ``import delierium`` does
not import this module, so delierium itself works without it.

* staircase: the leading and parametric derivatives of a Janet basis
* vector_fields, draw_field: generators as vector fields, with solution
  curves, in 2 or 3 coordinates; several projections side by side for
  generators in more coordinates (#182, #201)
* ode_solutions: solution curves of a scalar ODE, integrated numerically
* animate_flow, flow: the one-parameter group of a generator moving curves
* generator_latex, rk4, field_functions: the building blocks

A generator is a tuple of components (strings or SymPy expressions), one per
coordinate: the independent variables followed by the dependent ones, as
plain symbols, e.g. ``("x", "-y")`` with coordinates ``(x, y)`` is
x d/dx - y d/dy. Parameters get their numbers from ``values`` (a dict, keys
names or symbols); a parameter that is not in it is 1.

A picture shows the generator projected onto 2 or 3 coordinates (``axes``,
indices into the coordinates); the other coordinates are held at their
number in ``values``, or else at ``fixed``. ``ranges`` gives (min, max) per
coordinate; without it, ``box`` gives them for the axes shown, (-3, 3) each
by default.
"""

from collections.abc import Callable, Iterable, Mapping, Sequence
from typing import TYPE_CHECKING, Any

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.animation import FuncAnimation
from matplotlib.axes import Axes
from matplotlib.colors import Normalize
from matplotlib.figure import Figure
from sympy import Basic, Derivative, Expr, Symbol, lambdify, latex, oo, solve, sympify

if TYPE_CHECKING:
    from delierium.janet_basis import JanetBasis

__all__ = [
    "BOX",
    "animate_flow",
    "draw_field",
    "field_functions",
    "flow",
    "generator_latex",
    "ode_solutions",
    "rk4",
    "staircase",
    "vector_fields",
]

BOX = (-3, 3, -3, 3)

# a vector field: one component (a string or an expression) per coordinate
Generator = Sequence[str | Expr]
# numbers for the parameters, keyed by name or symbol
Values = Mapping[str | Basic, Any] | None
# (min, max) of each axis shown, one after the other
Box = tuple[float, ...]
Axes2 = tuple[int, int]
Axes3 = tuple[int, int, int]
# indices of the coordinates shown: 2 or 3 of them
AxesN = Sequence[int]
# (min, max) per coordinate
Ranges = Sequence[tuple[float, float]] | None
FieldFunction = Callable[..., np.ndarray]


def generator_latex(generator: Generator, coordinates: Sequence[Basic]) -> str:
    """The vector field sum c_i d/dv_i in LaTeX.

    >>> from sympy import symbols
    >>> x, y = symbols("x y")
    >>> generator_latex(("1", "0"), (x, y))
    '\\\\partial_{x}'
    >>> generator_latex(("x*y", "-y**2 - x"), (x, y))
    'x y\\\\,\\\\partial_{x} - \\\\left(x + y^{2}\\\\right)\\\\partial_{y}'
    """
    terms = []
    for c, v in zip(generator, coordinates, strict=True):
        c = sympify(c)
        if c == 0:
            continue
        sign, c = ("-", -c) if c.could_extract_minus_sign() else ("+", c)
        if c == 1:
            factor = ""
        elif c.is_Add:
            factor = rf"\left({latex(c)}\right)"
        else:
            factor = latex(c) + r"\,"
        terms.append(f"{sign} {factor}\\partial_{{{latex(v)}}}")
    text = " ".join(terms)
    return text.removeprefix("+ ") or "0"


def rk4(
    f: Callable[[np.ndarray], np.ndarray], state: np.ndarray, t_end: float, steps: int = 400
) -> np.ndarray:
    """Integrate state' = f(state) from 0 to t_end with the classical
    Runge-Kutta method; state may have columns (several solutions at once).
    Returns the states at all steps.

    >>> float(rk4(lambda s: s, np.array([1.0]), 1.0, 20)[-1][0])  # e
    2.71828...
    """
    h = t_end / steps
    path = [state]
    for _ in range(steps):
        k1 = f(state)
        k2 = f(state + h / 2 * k1)
        k3 = f(state + h / 2 * k2)
        k4 = f(state + h * k3)
        state = state + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        path.append(state)
    return np.array(path)


def _numbers(expr: Expr | str, keep: Iterable[Basic], values: Values) -> Expr:
    """expr with the values substituted and every other symbol not in keep 1.

    >>> from sympy import symbols
    >>> x, a, b = symbols("x a b")
    >>> _numbers(a * x + b, [x], {"a": 2})
    2*x + 1
    """
    e = sympify(expr).subs({sympify(k): sympify(v) for k, v in (values or {}).items()})
    return e.subs(dict.fromkeys(e.free_symbols - set(keep), 1))


def _held(
    coordinates: Sequence[Basic], axes: AxesN, fixed: float, values: Values
) -> dict[Basic, Any]:
    """The coordinates not on the axes, with their numbers: from values, or
    fixed.

    >>> from sympy import symbols
    >>> x, y, z, t = symbols("x y z t")
    >>> _held([x, y, z, t], (0, 1), 1.0, {"t": 2})
    {z: 1.0, t: 2}
    """
    given = {str(k): v for k, v in (values or {}).items()}
    return {c: given.get(str(c), fixed) for i, c in enumerate(coordinates) if i not in tuple(axes)}


def _held_text(coordinates: Sequence[Basic], axes: AxesN, fixed: float, values: Values) -> str:
    """The coordinates not shown and their numbers, for a title.

    >>> from sympy import symbols
    >>> x, y, z = symbols("x y z")
    >>> _held_text([x, y, z], (0, 1), 1.0, None), _held_text([x, y], (0, 1), 1.0, None)
    ('z = 1', '')
    """
    return ", ".join(
        f"{c} = {v:g}" if isinstance(v, (int, float)) else f"{c} = {v}"
        for c, v in _held(coordinates, axes, fixed, values).items()
    )


def _box(box: Box | None, axes: AxesN, ranges: Ranges) -> Box:
    """(min, max) of each axis shown: from ranges, else box if it has as many
    numbers, else (-3, 3).

    >>> _box(None, (0, 2), [(0, 1), (2, 3), (4, 5)]), _box(BOX, (0, 1, 2), None)
    ((0, 1, 4, 5), (-3, 3, -3, 3, -3, 3))
    """
    if ranges is not None:
        return tuple(v for i in axes for v in ranges[i])
    if box is not None and len(box) == 2 * len(axes):
        return tuple(box)
    return (-3, 3) * len(axes)


def field_functions(
    generator: Generator,
    coordinates: Sequence[Basic],
    axes: AxesN = (0, 1),
    fixed: float = 1.0,
    values: Values = None,
) -> list[FieldFunction]:
    """The components of the generator along the coordinates axes (2 or 3),
    as numpy functions of these coordinates; the other coordinates are held
    at their number in values, or else at fixed.

    >>> from sympy import symbols
    >>> x, y, z = symbols("x y z")
    >>> fx, fy = field_functions(("-y", "x"), [x, y])
    >>> fx(np.array([1.0, 2.0]), np.array([3.0, 4.0])), fy(np.array([1.0]), np.array([0.0]))
    (array([-3., -4.]), array([1.]))
    >>> [
    ...     float(f(1.0, 2.0, 3.0)[()])
    ...     for f in field_functions(("x", "y", "z*t"), [x, y, z], (0, 1, 2))
    ... ]
    [1.0, 2.0, 3.0]
    """
    shown = [coordinates[i] for i in axes]
    rest = _held(coordinates, axes, fixed, values)

    def component(i: int) -> FieldFunction:
        e = _numbers(sympify(generator[i]).subs(rest), shown, values)
        f = lambdify(shown, e, "numpy")
        return lambda *X: np.broadcast_to(f(*X), np.shape(X[0])).astype(float)

    return [component(i) for i in axes]


def draw_field(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    ax: Axes,
    generator: Generator,
    coordinates: Sequence[Basic],
    box: Box | None = BOX,
    axes: AxesN = (0, 1),
    fixed: float = 1.0,
    values: Values = None,
    n: int | None = None,
    title: str | None = None,
    ranges: Ranges = None,
) -> None:
    """Draw the generator, projected onto the coordinates axes: in 2 axes as
    streamlines, in 3 (ax a 3D axes, projection="3d") as arrows with a few
    integrated streamlines, colored by its length. n points per axis (40 in
    2D, 7 in 3D). The title names the coordinates not shown.

    >>> from sympy import symbols
    >>> x, y, z = symbols("x y z")
    >>> fig, ax = plt.subplots()
    >>> draw_field(ax, ("x", "y", "0"), [x, y, z])
    >>> ax.get_xlabel(), ax.get_ylabel(), ax.get_title().count("partial"), "z = 1" in ax.get_title()
    ('x', 'y', 2, True)
    >>> plt.close(fig)
    """
    if title is None:
        title = "$" + generator_latex(generator, coordinates) + "$"
        held = _held_text(coordinates, axes, fixed, values)
        if held:
            title += f"\n{held}"
    box = _box(box, axes, ranges)
    if len(axes) == 3:
        _draw_field_3d(ax, generator, coordinates, box, axes, fixed, values, n or 7)
        ax.set_title(title, fontsize=9)
        return
    n = n or 40
    fx, fy = field_functions(generator, coordinates, axes, fixed, values)
    X, Y = np.meshgrid(np.linspace(box[0], box[1], n), np.linspace(box[2], box[3], n))
    with np.errstate(all="ignore"):
        U, V = np.nan_to_num(fx(X, Y)), np.nan_to_num(fy(X, Y))
    shade = np.log1p(np.hypot(U, V))
    if shade.max() > 0:
        # the scale starts below 0, so that a field of constant length is not white
        ax.streamplot(
            X, Y, U, V, color=shade, cmap="Blues",
            norm=Normalize(-0.3 * shade.max(), shade.max()),
            density=1.1, linewidth=0.8, arrowsize=0.8,
        )  # fmt: skip
    else:
        ax.text(0.5, 0.5, "zero in this projection", transform=ax.transAxes,
                ha="center", va="center", color="0.4")  # fmt: skip
    ax.set_xlim(box[0], box[1])
    ax.set_ylim(box[2], box[3])
    ax.set_xlabel(str(coordinates[axes[0]]))
    ax.set_ylabel(str(coordinates[axes[1]]))
    ax.set_title(title, fontsize=9)


def _draw_field_3d(  # pylint: disable=too-many-arguments,too-many-positional-arguments,too-many-locals
    ax: Any,
    generator: Generator,
    coordinates: Sequence[Basic],
    box: Box,
    axes: AxesN,
    fixed: float,
    values: Values,
    n: int,
) -> None:
    """draw_field in 3 axes: arrows on an n x n x n grid, normalized and
    colored by the length, and streamlines from a few points of the box.

    >>> from sympy import symbols
    >>> x, y, z = symbols("x y z")
    >>> fig = plt.figure()
    >>> ax = fig.add_subplot(projection="3d")
    >>> _draw_field_3d(ax, ("1", "0", "z"), [x, y, z], (-1, 1) * 3, (0, 1, 2), 1.0, None, 3)
    >>> ax.get_zlabel(), len(ax.collections) > 0
    ('z', True)
    >>> plt.close(fig)
    """
    functions = field_functions(generator, coordinates, axes, fixed, values)
    grid = np.meshgrid(*(np.linspace(box[2 * k], box[2 * k + 1], n) for k in range(3)))
    with np.errstate(all="ignore"):
        U = [np.nan_to_num(f(*grid)) for f in functions]
    length = np.sqrt(sum(u**2 for u in U))
    shade = np.log1p(length)
    if shade.max() > 0:
        step = min(box[2 * k + 1] - box[2 * k] for k in range(3)) / max(n - 1, 1)
        unit = [np.where(length > 0, u / np.where(length > 0, length, 1), 0) for u in U]
        colors = plt.get_cmap("Blues")(Normalize(-0.3 * shade.max(), shade.max())(shade.ravel()))
        ax.quiver(*grid, *unit, length=0.8 * step, colors=colors, linewidth=0.8)
        _streamlines_3d(ax, functions, box)
    else:
        ax.text2D(0.5, 0.5, "zero in this projection", transform=ax.transAxes,
                  ha="center", va="center", color="0.4")  # fmt: skip
    for k, setter in enumerate((ax.set_xlim, ax.set_ylim, ax.set_zlim)):
        setter(box[2 * k], box[2 * k + 1])
    ax.set_xlabel(str(coordinates[axes[0]]))
    ax.set_ylabel(str(coordinates[axes[1]]))
    ax.set_zlabel(str(coordinates[axes[2]]))


def _streamlines_3d(ax: Any, functions: list[FieldFunction], box: Box, count: int = 12) -> None:
    """Integral curves of the field through count points of the box, both
    directions, cut off where they leave it (mplot3d has no streamplot).

    >>> fig = plt.figure()
    >>> ax = fig.add_subplot(projection="3d")
    >>> one = lambda *X: np.ones_like(X[0])
    >>> _streamlines_3d(ax, [one, one, one], (-1, 1) * 3, count=2)
    >>> len(ax.lines)
    4
    >>> plt.close(fig)
    """
    rng = np.random.default_rng(1)
    lo, hi = np.array(box[0::2], dtype=float), np.array(box[1::2], dtype=float)
    seeds = rng.uniform(lo, hi, (count, 3)).T
    size = float(np.max(hi - lo))

    def f(s: np.ndarray) -> np.ndarray:
        v = np.array([g(*s) for g in functions])
        norm = np.sqrt((v**2).sum(axis=0))
        return np.where(norm > 0, v / np.where(norm > 0, norm, 1), 0)  # unit speed

    for direction in (1, -1):
        with np.errstate(all="ignore"):
            path = rk4(f, seeds, direction * size, 80)
        inside = ((path >= lo[None, :, None]) & (path <= hi[None, :, None])).all(axis=1)
        path = np.where(np.cumprod(inside, axis=0)[:, None, :] > 0, path, np.nan)
        for k in range(count):
            ax.plot(*path[:, :, k].T, color="C0", lw=0.8, alpha=0.7)


def flow(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    generator: Generator,
    coordinates: Sequence[Basic],
    points: np.ndarray,
    eps: float,
    axes: AxesN = (0, 1),
    fixed: float = 1.0,
    values: Values = None,
    steps: int = 60,
) -> np.ndarray:
    """The points (one row per axis, 2 or 3, by N) moved by eps along the
    flow of the generator, computed numerically from its vector field.

    >>> from sympy import symbols
    >>> x, y, z = symbols("x y z")
    >>> np.round(flow(("1", "0"), [x, y], np.array([[0.0], [1.0]]), 0.5), 6)
    array([[0.5],
           [1. ]])
    >>> np.round(flow(("0", "0", "1"), [x, y, z], np.zeros((3, 1)), 2.0, (0, 1, 2)), 6).ravel()
    array([0., 0., 2.])
    """
    if eps == 0:
        return points
    functions = field_functions(generator, coordinates, axes, fixed, values)
    with np.errstate(all="ignore"):
        return rk4(lambda s: np.array([f(*s) for f in functions]), points, eps, steps)[-1]


def ode_solutions(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    ode: Expr,
    y: Expr,
    box: Box = BOX,
    count: int = 8,
    values: Values = None,
    seed: int = 1,
    steps: int = 300,
) -> list[np.ndarray]:
    """Solution curves (2 x N arrays of x and y) of the scalar ODE ode = 0 for
    y = y(x), through random points of the box, with random values of the
    higher derivatives there; [] if it cannot be solved for its highest
    derivative.

    >>> from sympy import Function, symbols
    >>> x = symbols("x")
    >>> y = Function("y")(x)
    >>> curves = ode_solutions(y.diff(x) - y, y, count=2)
    >>> len(curves), curves[0].shape
    (2, (2, 602))
    >>> ode_solutions(y, y)
    []
    """
    x = y.args[0]
    n = max((len(d.variables) for d in ode.atoms(Derivative) if d.expr == y), default=0)
    if n == 0:
        return []
    jets = [Symbol(f"_p{i}") for i in range(n + 1)]
    flat = ode.subs({Derivative(y, (x, i)): jets[i] for i in range(n, 0, -1)}).subs(y, jets[0])
    flat = _numbers(flat, (x, *jets), values)
    roots = [r for r in solve(flat, jets[n]) if r.is_real is not False]
    if not roots:
        return []
    F = lambdify((x, *jets[:n]), roots[0], "numpy")

    def f(s: np.ndarray) -> np.ndarray:
        return np.array([np.ones_like(s[0]), *s[2:], F(*s)])

    rng = np.random.default_rng(seed)
    curves = []
    for _ in range(count):
        x0, y0 = rng.uniform(box[0], box[1]), rng.uniform(box[2], box[3])
        start = np.array([x0, y0, *rng.uniform(-1, 1, n - 1)])
        parts = []
        for length in (box[1] - x0, box[0] - x0):
            with np.errstate(all="ignore"):
                path = rk4(f, start, length, steps)[:, :2]
            path[~np.isfinite(path).all(axis=1)] = np.nan
            path[np.abs(path[:, 1]) > 10 * max(map(abs, box))] = np.nan
            parts.append(path)
        curves.append(np.concatenate([parts[1][::-1], parts[0]]).T)
    return curves


def vector_fields(  # pylint: disable=too-many-arguments,too-many-positional-arguments,too-many-locals
    generators: Sequence[Generator],
    coordinates: Sequence[Basic],
    curves: Iterable[np.ndarray] = (),
    box: Box = BOX,
    axes: AxesN = (0, 1),
    fixed: float = 1.0,
    values: Values = None,
    columns: int = 4,
    projections: Sequence[AxesN] | None = None,
    ranges: Ranges = None,
) -> Figure:
    """A figure of the generators, with the curves (red) on top.

    With one projection (axes, 2 or 3 coordinates): one panel per generator,
    columns per row. With projections, e.g. [(0, 1, 2), (0, 1, 3), (0, 2)]
    for 4 coordinates: one row per generator, one column per projection, 3D
    panels for 3 axes (#201). A curve with one row per coordinate is
    projected onto each panel; one with 2 rows is drawn in the 2D panels as
    it is (its rows the axes shown).

    >>> from sympy import symbols
    >>> x, y, z, t = symbols("x y z t")
    >>> fig = vector_fields([("1", "0"), ("-y", "x")], [x, y])
    >>> len(fig.axes)
    2
    >>> plt.close(fig)
    >>> fig = vector_fields(
    ...     [("1", "0", "0", "t"), ("x", "y", "z", "0")],
    ...     [x, y, z, t],
    ...     projections=[(0, 1, 2), (0, 1, 3), (0, 2)],
    ... )
    >>> len(fig.axes), [ax.name for ax in fig.axes[:3]]
    (6, ['3d', '3d', 'rectilinear'])
    >>> plt.close(fig)
    """
    curves = list(curves)
    if projections is None:
        projections = [axes]
        columns = min(len(generators), columns)
        rows = -(-len(generators) // columns)
        panels = [(g, axes, k + 1) for k, g in enumerate(generators)]
    else:
        columns, rows = len(projections), len(generators)
        panels = [
            (g, p, r * columns + c + 1)
            for r, g in enumerate(generators)
            for c, p in enumerate(projections)
        ]
    fig = plt.figure(figsize=(4 * columns, 3.8 * rows))
    for g, p, k in panels:
        ax = fig.add_subplot(rows, columns, k, **({"projection": "3d"} if len(p) == 3 else {}))
        draw_field(ax, g, coordinates, box, p, fixed, values, ranges=ranges)
        for c in curves:
            if len(c) == len(coordinates):
                ax.plot(*(c[i] for i in p), color="C3", lw=1, alpha=0.8)
            elif len(c) == len(p):
                ax.plot(*c, color="C3", lw=1, alpha=0.8)
    fig.tight_layout()
    return fig


def animate_flow(  # pylint: disable=too-many-arguments,too-many-positional-arguments
    generator: Generator,
    coordinates: Sequence[Basic],
    curves: Sequence[np.ndarray],
    box: Box = BOX,
    axes: AxesN = (0, 1),
    fixed: float = 1.0,
    values: Values = None,
    eps: float = 0.5,
    frames: int = 21,
    ranges: Ranges = None,
) -> FuncAnimation:
    """An animation of the curves (one row per axis, 2 or 3) moved by the
    flow of the generator, for eps from -eps to eps; show it in Jupyter with
    HTML(animation.to_jshtml()). In 3 axes the curves may be a point cloud
    or the rows of a surface.

    >>> from sympy import symbols
    >>> x, y, z = symbols("x y z")
    >>> line = np.array([[0.0, 1.0], [1.0, 1.0]])
    >>> animation = animate_flow(("-y", "x"), [x, y], [line], frames=3)
    >>> type(animation).__name__
    'FuncAnimation'
    >>> line3 = np.array([[0.0, 1.0], [1.0, 1.0], [0.0, 0.0]])
    >>> "<script" in animate_flow(
    ...     ("-y", "x", "1"), [x, y, z], [line3], axes=(0, 1, 2), frames=2
    ... ).to_jshtml()
    True
    """
    three = len(axes) == 3
    fig = plt.figure(figsize=(5, 5), dpi=60)
    ax: Any = fig.add_subplot(projection="3d") if three else fig.add_subplot()
    draw_field(ax, generator, coordinates, box, axes, fixed, values, n=5 if three else 30,
               ranges=ranges)  # fmt: skip
    drawn = [ax.plot(*([[]] * len(axes)), color="C3", lw=2)[0] for _ in curves]
    text = ax.text2D if three else ax.text
    label = text(0.02, 0.96, "", transform=ax.transAxes, fontsize=11,
                 bbox={"facecolor": "white", "alpha": 0.8, "lw": 0})  # fmt: skip

    def frame(e: float) -> list[Any]:
        for line, c in zip(drawn, curves, strict=True):
            p = np.where(np.abs(q := flow(generator, coordinates, c, e, axes, fixed, values)) > 50,
                         np.nan, q)  # fmt: skip
            if three:
                line.set_data_3d(*p)
            else:
                line.set_data(*p)
        label.set_text(f"ε = {e:+.2f}")
        return drawn

    animation = FuncAnimation(
        fig, frame, frames=np.linspace(-eps, eps, frames), interval=150, blit=not three
    )
    plt.close(fig)
    return animation


def _orders(
    janet: "JanetBasis", derivatives: Iterable[Basic]
) -> set[tuple[Basic, tuple[int, ...]]]:
    """The derivatives as (function, orders by the context's variables).

    >>> from sympy import Function, symbols
    >>> from delierium import JanetBasis
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> janet = JanetBasis([z.diff(x, 2), z.diff(y)], [z], [x, y])
    >>> sorted(_orders(janet, [z.diff(x), z]), key=str)
    [(z(x, y), (0, 0)), (z(x, y), (1, 0))]
    """
    context = janet.context
    return {
        (d.expr, tuple(context.order_of_derivative(d)))
        if isinstance(d, Derivative)
        else (d, (0,) * len(context.independent))
        for d in derivatives
    }


def staircase(
    janet: "JanetBasis", names: Mapping[Any, Any] | None = None, title: str = ""
) -> Figure:
    """The staircase of a Janet basis: for each unknown function a grid of
    its derivatives, (i, j) meaning i times by the first and j times by the
    second variable. Red squares are the leading derivatives, grey points
    their derivatives, green points the parametric derivatives, whose number
    is the dimension of the solution space. With more than two variables,
    one row per order 0, 1, 2 in the third variable (0 in the others).

    names renames variables in the labels, e.g. {"y": "u"}.

    >>> from sympy import Function, symbols
    >>> from delierium import JanetBasis
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> fig = staircase(JanetBasis([z.diff(x, 2), z.diff(y)], [z], [x, y]))
    >>> fig.axes[0].get_title(), fig._suptitle.get_text()
    ('z', 'dimension 2')
    >>> plt.close(fig)
    """
    names = {str(k): str(v) for k, v in (names or {}).items()}
    variables = [names.get(str(v), str(v)) for v in janet.context.independent]
    unknowns = list(janet.context.dependent)
    leading = _orders(janet, janet.type().leaders)
    top = max([sum(o) for _, o in leading] + [1]) + 2
    slices = [0] if len(variables) == 2 else [0, 1, 2]
    rest = len(variables) - 3
    # the largest total order a grid point has
    highest = 2 * top + (max(slices) if rest >= 0 else 0)
    principal = _orders(janet, janet.principal_derivatives(highest))
    # never None: max_order is given
    parametric = _orders(janet, janet.parametric_derivatives(highest) or [])

    fig, panels = plt.subplots(
        len(slices), len(unknowns), squeeze=False,
        figsize=(3.2 * len(unknowns), 3.2 * len(slices)),
    )  # fmt: skip
    for col, f in enumerate(unknowns):
        for row, k in enumerate(slices):
            ax = panels[row][col]
            for i in range(top + 1):
                for j in range(top + 1):
                    point = (f, (i, j) + (((k,) + (0,) * rest) if rest >= 0 else ()))
                    if point in leading:
                        ax.plot(i, j, "s", color="C3", ms=11)
                    elif point in principal:
                        ax.plot(i, j, "o", color="0.75", ms=6)
                    elif point in parametric:
                        ax.plot(i, j, "o", color="C2", ms=8)
            ax.set_xticks(range(top + 1))
            ax.set_yticks(range(top + 1))
            ax.set_xlabel(f"order in {variables[0]}")
            ax.set_ylabel(f"order in {variables[1]}")
            name = str(f.func)
            if rest >= 0:
                name += f", order {k} in {variables[2]}"
            ax.set_title(name, fontsize=10)
            ax.set_aspect("equal")
    dimension = janet.type().dimension
    fig.suptitle(f"{title}{': ' if title else ''}dimension {'∞' if dimension == oo else dimension}")
    fig.tight_layout()
    return fig
