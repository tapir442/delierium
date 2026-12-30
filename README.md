# delierium
<span style="font-size:30px;"><b>D</b>ifferential <b>E</b>quations' <b>LIE</b> symmetries <b>R</b>esearch <b>I</b>nstr<b>UM</b>ent</span>

Lie point symmetries of ordinary and partial differential equations with Python and SymPy,
using Janet bases.

delierium computes

* the **determining equations** of the Lie point symmetries of an ODE, a system of ODEs, a
  scalar PDE or a system of PDEs,
* **Janet bases** of linear systems of PDEs, in particular of these determining equations,
  fraction free, with the conditions they assume (factors assumed nonzero, special cases of
  the parameters),
* from a Janet basis its **rank** (the dimension of the solution space, for determining
  equations the dimension of the Lie algebra of point symmetries), its **parametric** and
  **principal derivatives** and its type,
* the **structure of the symmetry algebra** and its type, from the Janet basis of the
  determining equations without solving them, or from given generators,
* **checks** of given generators, and **scaling symmetries** without the determining
  equations,
* **group classifications** and the algebraic and differential **Thomas decomposition**,
* **pictures**: the staircase of a Janet basis, symmetry generators as vector fields with
  solution curves, their flows as animations.

A catalogue of about 1040 equations with known symmetries from the literature checks it
(see *Tests*). Solving the determining equations for the infinitesimals themselves is not
part of it yet ([#9](https://github.com/tapir442/delierium/issues/9)).

# Release notes

See [Release_Notes.md](https://github.com/tapir442/delierium/blob/main/Release_Notes.md), with the
roadmap at the top.

# Installation

    pip install delierium            # the package, needs Python 3.13 or newer
    pip install "delierium[plot]"    # with matplotlib, for delierium.visualization

delierium runs on Python 3.13, 3.14 and 3.15; the whole test suite passes on each of them.
With uv, choose the version with `--python`, e.g. `uv sync --python 3.13` for the
environment of the project, or, without touching it,

    uv run --isolated --python 3.13 --group test pytest

From the sources, with [uv](https://docs.astral.sh/uv/):

    git clone https://github.com/tapir442/delierium.git
    cd delierium
    uv sync                          # the package and the development tools
    uv sync --group notebooks        # also JupyterLab and matplotlib, for the notebooks

# Two examples

**A hanging chain.** The catenary, the shape of a chain hanging under gravity, satisfies
y'' = sqrt(1 + y'²)/a. Its symmetries are the two translations; `integrate_ode` reduces the
order by them and integrates back (SymPy's `dsolve` needs minutes for it):

    >>> from sympy import Function, Symbol, diff, sqrt
    >>> from delierium import integrate_ode, lie_symmetries
    >>> x, a = Symbol("x"), Symbol("a", positive=True)
    >>> y = Function("y")(x)
    >>> chain = diff(y, x, 2) - sqrt(1 + diff(y, x) ** 2) / a
    >>> print(lie_symmetries(chain, y, x).generators())
    [(0, 1), (1, 0)]
    >>> print(integrate_ode(chain, y, x))
    [Eq(y(x), C2 + a*cosh((C1 - x)/a))]

**Heat conduction.** The heat equation u_t = u_xx has a 6-dimensional symmetry algebra, and
the superposition of solutions. Generators are written (ξ_x, ξ_t, η):

    >>> t = Symbol("t")
    >>> u = Function("u")(x, t)
    >>> heat = diff(u, t) - diff(u, x, 2)
    >>> generators = lie_symmetries(heat, u, [x, t]).generators()
    >>> print(generators[1], generators[5])
    (0, 0, u) (x/2, t, 0)

The scaling x/2 ∂x + t ∂t, combined with -u/2 ∂u, keeps the total heat ∫u dx fixed. Its
invariant solutions u = F(ζ)/√t, ζ = x/√t, satisfy an ODE, and `integrate_ode` solves it:

    >>> from delierium import similarity_reduction
    >>> u_ = generators[1][2]
    >>> reduction = similarity_reduction(heat, (x / 2, t, -u_ / 2), u, [x, t])
    >>> print(reduction.ansatz)
    [Eq(u(x, t), F(x/sqrt(t))/sqrt(t))]
    >>> F, zeta = Function("F"), Symbol("zeta")
    >>> print(integrate_ode(reduction.equations[0], F(zeta), zeta))
    [Eq(F(zeta), C1*exp(-zeta**2/4) + sqrt(pi)*C2*exp(-zeta**2/4)*erfi(zeta/2))]

With C2 = 0 and C1 = 1/√(4π) this is the heat kernel u = exp(-x²/4t)/√(4πt): the
temperature after a unit of heat is put in at x = 0.

# Handbook or symmetries? A guide for beginners

There are two ways to solve an ODE in closed form, and `integrate_ode` uses both.

**Lie symmetries.** A symmetry is a transformation of x and y that maps solutions to
solutions, like a shift x → x + ε or a scaling x → λx, y → y/λ. It is written as a
generator (ξ, η): the infinitesimal change x → x + ε ξ, y → y + ε η. Each symmetry lowers
the order of the ODE by one, so an ODE of order n with n symmetries (of a suitable algebra)
can be integrated by quadratures. `lie_symmetries` finds the symmetries without knowing
anything about the equation, and `integrate_ode(ode, y, x, generators=...)` integrates
with them.

**Handbook transformations.** Polyanin and Zaitsev's *Handbook of exact solutions for
ordinary differential equations* sorts ODEs into classes (Riccati, Abel, Emden-Fowler,
linear, ...) and gives each class its own transformation into something solvable.
`integrate_ode` recognizes these classes first and tries the symmetries only after them.
Equations with arbitrary functions of x and y, like y' = f(x + y), are solved by taking
the argument of the function as the new variable.
Equations with arbitrary functions of y' too, like Clairaut's y = x y' + f(y'), are
solved with such arguments as coordinates, often as a curve x(p), y(p). For equations of
second order these are two steps, each with a constant.

Neither replaces the other. Four equations from the handbook, solved both ways:

| Equation | Class | Handbook | Symmetries |
|---|---|---|---|
| y' = y² − 2/x² | Riccati | explicit | explicit (scaling) |
| y'' = A y²/x⁵ | Emden-Fowler | parametric | parametric (two symmetries) |
| y'' = (a²x² + a) y | linear | explicit (erfi) | fails: one symmetry found |
| y y' − y = A/x² | Abel | parametric (Bessel) | fails: only trivial symmetries |

**A Riccati equation.** The handbook finds a particular solution y0 = −2/x from the terms
of the equation; y = y0 + 1/v then makes the equation linear in v:

    >>> from sympy import Function, Symbol, diff
    >>> from delierium import integrate_ode, lie_symmetries
    >>> x, a, A = Symbol("x"), Symbol("a"), Symbol("A")
    >>> y = Function("y")(x)
    >>> riccati = diff(y, x) - y**2 + 2 / x**2
    >>> print(integrate_ode(riccati, y, x))
    [Eq(y(x), -2/x + 1/(x**4*(C1 + 1/(3*x**3))))]

The equation keeps its form under x → λx, y → y/λ: the generator (−x, y). Every first-order
ODE has infinitely many symmetries, and `lie_symmetries` lists the ones of a simple form; one
is enough:

    >>> generators = lie_symmetries(riccati, y, x).generators()
    >>> print(generators[0])
    (-x, y)
    >>> print(integrate_ode(riccati, y, x, generators=generators[:1]))
    [Eq(y(x), (-2*C1**3*x**3 - 1)/(C1**3*x**4 - x))]

The same solutions, with the constant named differently.

**An Emden-Fowler equation.** The handbook maps y'' = A xⁿ yᵐ by discrete transformations
(x → 1/x and others) to an equation without x, and maps its solutions back as curves
x(p), y(p):

    >>> emden_fowler = diff(y, x, 2) - A * y**2 / x**5
    >>> print(integrate_ode(emden_fowler, y, x)[0])
    ParametricSolution(parameter=_p, x=1/(C2 + Integral(-sqrt(6)*sqrt(1/(A*(_rho**3 - C1**3)))/2, (_rho, _p))), y=_p/(C2 + Integral(-sqrt(6)*sqrt(1/(A*(_rho**3 - C1**3)))/2, (_rho, _p))))

It has two symmetries, a scaling and a projective transformation, enough for a second-order
ODE; they give curves as well, with other integrals:

    >>> generators = lie_symmetries(emden_fowler, y, x).generators()
    >>> print(generators)
    [(x/3, y), (x**2, x*y)]
    >>> print(integrate_ode(emden_fowler, y, x, generators=generators)[0])
    ParametricSolution(parameter=p, x=-1/(C2 + Integral(...)), y=...)

**A linear equation.** The handbook solves the Riccati equation of w = y'/y, finds
y1 = exp(a x²/2) and the second solution by reduction of order:

    >>> linear = diff(y, x, 2) - (a**2 * x**2 + a) * y
    >>> print(integrate_ode(linear, y, x))
    [Eq(y(x), C1*exp(a*x**2/2) - sqrt(pi)*C2*exp(a*x**2/2)*erfi(a*x/sqrt(-a))/(2*sqrt(-a)))]

A linear second-order ODE has eight symmetries, but seven of them are built from its
solutions: to find them one has to solve the equation first. `lie_symmetries` finds the
eighth, y → λy. The order it removes leaves a first-order Riccati equation that inherits no
symmetry; `integrate_ode` integrates it anew, as an equation of its own (#43):

    >>> generators = lie_symmetries(linear, y, x).generators()
    >>> print(generators)
    [(0, y)]
    >>> print(integrate_ode(linear, y, x, generators=generators))
    [Eq(y(x), C2*(C1*sqrt(-a) + sqrt(pi)*erfi(x*sqrt(-a))/2)*exp(a*x**2/2)/sqrt(-a))]

**An Abel equation.** The handbook reduces it to a canonical form w w' − w = Φ(ξ) and looks Φ
up in a table of solvable cases; the solution is a curve in Bessel functions:

    >>> abel = y * diff(y, x) - y - A / x**2
    >>> print(integrate_ode(abel, y, x)[0])
    ParametricSolution(parameter=_tau, x=6**(1/3)*_tau**(4/3)*(-A)**(1/3)*(C1*bessely(1/3, _tau) + besselj(1/3, _tau))**2/...)

The symmetries that `lie_symmetries` finds are trivial: η − y' ξ is a multiple of the
equation, zero on every solution, so they move each solution along itself and do not help:

    >>> from sympy import cancel
    >>> xi, eta = lie_symmetries(abel, y, x).generators()[0]
    >>> print(xi, eta)
    x**2*y A + x**2*y
    >>> print(cancel((eta - diff(y, x) * xi).subs(Symbol("y"), y) / abel))
    -x**2

**What to take from this.** Symmetries are general: they need no table, they work on PDEs
and systems as well (the heat equation above), and they show the structure of the solutions.
The handbook is specific: when an equation belongs to one of its classes, it gives the
solution even where the symmetries are too few (the Abel equation) or need the solutions
themselves (the linear equation). `integrate_ode` tries the handbook classes first; pass
`generators` to force the symmetry route, or `lie_symmetries(...).generators()` to see what
the symmetries are.

# An equation of your own: no handbook needed

Suppose your model gives an ODE that no handbook lists, made up here for the example:

    y'' = y'²/y + y² y'

SymPy's `dsolve` gives up on it (`NotImplementedError` in SymPy 1.14). The symmetry approach
needs no table: find the symmetries, look at their structure, integrate.

**1. Find the symmetries.** `lie_symmetries` solves the determining equations:

    >>> from sympy import Eq, Function, Symbol, checkodesol, diff, solve
    >>> from delierium import integrate_ode, lie_symmetries, symmetry_algebra
    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> ode = diff(y, x, 2) - diff(y, x) ** 2 / y - y**2 * diff(y, x)
    >>> generators = lie_symmetries(ode, y, x).generators()
    >>> print(generators)
    [(1, 0), (-2*x, y)]

Two symmetries: the shift x → x + c, and the scaling x → λ⁻²x, y → λy (the generator
(−2x, y)). You can often guess such symmetries by looking at the equation; the computation
finds all point symmetries, including ones that are hard to guess.

**2. Look at their structure.** A second-order ODE needs two symmetries that form a
*solvable* algebra; then it integrates by quadratures alone (Lie's theorem):

    >>> algebra = symmetry_algebra(ode, y, x)
    >>> print(algebra.type(), algebra.is_solvable())
    l2,1 True

**3. Integrate.** `integrate_ode` reduces the order with one symmetry and integrates the
first-order equation that is left with the other (without the generators it chooses among
all its methods, and the solution may have another form):

    >>> (solution,) = integrate_ode(ode, y, x, generators)
    >>> print(solution)
    Eq(x, C2 + log(-C1**2 + y(x)**2)/C1**2 - 2*log(y(x))/C1**2)

The solution is implicit. Solving it for y gives y = ±C1/√(1 − exp(C1²(x − C2))), and SymPy's
`checkodesol` confirms both branches:

    >>> [checkodesol(ode, Eq(y, branch)) for branch in solve(solution, y)]
    [(True, 0), (True, 0)]

**When the symmetries are not enough.**

* *Many symmetries.* With eight, a second-order ODE can be mapped to y'' = 0.
  `is_linearizable` tells, for example for y'' = (y'² + y'³)/y:

      >>> from delierium import is_linearizable
      >>> is_linearizable(diff(y, x, 2) - (diff(y, x) ** 2 + diff(y, x) ** 3) / y, y, x)
      True

* *One symmetry.* `reduce_order` lowers the order by one; the reduced equation may belong
  to a handbook class after all (Riccati, Abel, ...), which `integrate_ode` tries.
* *No symmetries.* The point symmetries are only one kind; then the handbook
  transformations, or a different formulation of the model, are the way.
* *A PDE.* `lie_symmetries` works the same way; `similarity_reduction` turns a symmetry into
  an ODE for the invariant solutions (the heat equation above).

# How to use

### The determining equations of an ODE

The Blasius equation `y''' + y y'' = 0`. `lie_derivative_printer` writes them in the notation
of Lie: `X_xy` is the second derivative of the infinitesimal `X` by `x` and `y`.

    >>> from sympy import Function, Symbol, diff
    >>> from delierium import lie_derivative_printer, overdetermined_system_ode
    >>> x = Symbol("x")
    >>> y = Function("y")(x)
    >>> ode = diff(y, x, 3) + y * diff(y, x, 2)
    >>> determining = overdetermined_system_ode(ode, [y], [x])
    >>> for e in lie_derivative_printer(determining, [y], [x], output="text"):
    ...     print(e)
    Y_xx*y + Y_xxx
    -9*X_xy + X_y*y + 3*Y_yy
    -3*X_xyy - X_yy*y + Y_yyy
    -X_xx*y - X_xxx + 3*Y_xxy + 2*Y_xy*y
    -3*X_xxy - 2*X_xy*y + 3*Y_xyy + Y_yy*y
    X_x*y - 3*X_xx + Y + 3*Y_xy
    X_y
    X_yy
    X_yyy

In JupyterLab, `lie_derivative_printer` without `output` renders them as formulas, and `ltf`
does so for a single expression. `overdetermined_system_odes`, `overdetermined_system_pde` and
`overdetermined_system_pdes` work the same way for systems of ODEs, scalar PDEs and systems of
PDEs (one equation per dependent variable, each solved for a derivative of its own variable).

### Their Janet basis

    >>> from delierium import janet_basis_from_ode
    >>> for e in janet_basis_from_ode(ode, y, x):
    ...     print(e)
    D(X(y(x), x), x) + (1/y(x)) * Y(y(x), x)
    D(X(y(x), x), y(x))
    D(Y(y(x), x), x)
    D(Y(y(x), x), y(x)) + (-1/y(x)) * Y(y(x), x)

Every derivative of `X` and `Y` is determined by these four equations, only the values of
`X` and `Y` themselves are free: the Blasius equation has a two-dimensional Lie algebra of
point symmetries, `d/dx` and `x d/dx - y d/dy`.

### The dimension and structure of the symmetry algebra

`determining_janet_basis` gives the Janet basis of the determining equations as a
`JanetBasis` (for an ODE, a system of ODEs, a scalar PDE or a system of PDEs); its `rank()` is the dimension of
the symmetry algebra. `symmetry_algebra` computes the structure of the algebra from it,
without solving for the generators:

    >>> from delierium import determining_janet_basis, symmetry_algebra
    >>> determining_janet_basis(ode, y, x).rank()
    2
    >>> algebra = symmetry_algebra(ode, y, x)
    >>> algebra.derived_series(), algebra.is_abelian()
    ([2, 1, 0], False)
    >>> print(algebra.type())
    l2,1

`l2,1` is the non-abelian two-dimensional algebra, `[X1, X2] = X1`, in the names of Schwarz.
A first-order ODE always has infinitely many symmetries:

    >>> determining_janet_basis(diff(y, x) - y**2, y, x).rank()
    oo

`inherited_symmetries` finds finitely many of them, for first-order ODEs and systems: those
of the differentiated equation that the first-order one admits, and their brackets (Sinkala
2023). y' = 2 y/x from y'' = 2 (x y' - y)/x**2, with brackets:

    >>> from delierium import inherited_symmetries
    >>> print(inherited_symmetries(diff(y, x) - 2 * y / x, y, x))
    [(0, y), (x, 0), (0, x**2), (x**2, 2*x*y), (y, 2*y**2/x), (y/x, y**2/x**2)]

`lie_symmetries` does all of it in one call:

    >>> from delierium import lie_symmetries
    >>> s = lie_symmetries(ode, y, x)
    >>> print(s.dimension, s.algebra.type().name, s.symmetry_class())
    2 l2,1 S^3_{2,2}

and finds the generators by an ansatz (polynomials, with `log`, `sqrt`, `exp` of the
coordinates if needed); `complete` tells whether there are as many as the dimension:

    >>> generators = s.generators()
    >>> generators, s.complete(generators)
    ([(1, 0), (-x, y)], True)

### Solving the determining equations

`generators()` calls the solver of `delierium.solve`. It is extensible: the solver is a list
of steps, each a plain Python function, and you can write your own steps and put them into
the list.

The solver works on a `SolverState`:

* `state.system`: the remaining linear equations (each `= 0`)
* `state.functions`, `state.constants`: the remaining unknown functions and constants
* `state.infinitesimals`: the infinitesimals in terms of these unknowns
* `state.coordinates`, `state.dimension`: of the symmetry algebra
* `state.generators`: `None` until a step finds them

A step is a function `step(state) -> bool` that returns whether it changed the state. It
changes the state in one of two ways:

* `state.substitute(unknown, solution, new)`: replaces an unknown function or constant by
  `solution`, in the equations and the infinitesimals, and splits the equations again; `new`
  are the new unknowns in `solution`, made with `state.fresh_function(arguments)` and
  `state.fresh_constant()`
* `state.generators = [...]`: the generators; this ends the solver

and reports what it did with `state.log(message)`. `run_steps` applies the first step that
changes the state, then starts again from the first one, until a step sets the generators or
none changes the state. If then no equations and unknown functions are left, the generators
are those of the remaining constants. Every generator is checked against the determining
equations.

The default steps, `default_steps(max_degree, functions)`, in this order:

* `integrate_one_term`: an equation `c * d^alpha g = 0`, `g` a polynomial in the
  variables of `alpha` with new unknown functions as coefficients
* `solve_linear_ode`: a linear ODE in one unknown of one variable, by `dsolve`
* `solve_euler_ode`: a linear ODE of Euler type in `alpha v + beta`, also with symbolic
  exponents, `(a y + b)**(c/a)`
* `ansatz`: the remaining unknowns as linear combinations of monomials of degree
  `<= max_degree` in their variables and in `functions` (by default the families of
  `candidate_functions`: `log v`, `sqrt v`, `exp v`, `sin v`, ...); this step ends the
  solver

`trace=True` prints every step, `trace=2` also their details:

    >>> generators = s.generators(trace=True)
    solving 4 determining equations for [X(y, x), Y(y, x)] in [x, y], dimension 2
      integrate: Derivative(X(y, x), y) = 0  ->  X(y, x) = F1(x)
      integrate: Derivative(Y(y, x), x) = 0  ->  Y(y, x) = F2(y)
      solve: y*Derivative(F2(y), y) - F2(y) = 0  ->  F2(y) = c3*y  (dsolve)
      solve: c3 + Derivative(F1(x), x) = 0  ->  F1(x) = -c3*x + c4  (dsolve)
    ansatz: degree 1, functions [], [] monomials, 2 unknowns
      0 equations -> 0 conditions (); rank 0 -> 2 solutions (... s)
    -> 2 = dimension: done
    result: 2 generators of dimension 2, complete

A step of your own: an unknown that occurs in an equation without derivatives is eliminated
by it. `solve_determining_equations(system, infinitesimals, coordinates, dimension, steps)`
works on any linear system; `generators(steps=...)` takes the same list:

    >>> from sympy import Derivative, symbols
    >>> from delierium.solve import default_steps, solve_determining_equations
    >>> def eliminate(state):
    ...     for e in state.system:
    ...         for g in state.functions:
    ...             if e.has(g) and not any(d.expr == g for d in e.atoms(Derivative)):
    ...                 coefficient = e.diff(g)
    ...                 if coefficient != 0 and not coefficient.has(g):
    ...                     solution = -e.subs(g, 0) / coefficient
    ...                     state.log(f"  eliminate: {g} = {solution}")
    ...                     state.substitute(g, solution)
    ...                     return True
    ...     return False
    >>> x, y = symbols("x y")
    >>> X, Y = Function("X")(x, y), Function("Y")(x, y)
    >>> system = [X - y * diff(Y, y), diff(Y, x), diff(Y, y, 2)]
    >>> steps = [eliminate, *default_steps()]
    >>> solve_determining_equations(system, [X, Y], [x, y], 2, steps, trace=True)
    solving 3 determining equations for [X(x, y), Y(x, y)] in [x, y], dimension 2
      eliminate: X(x, y) = y*Derivative(Y(x, y), y)
      integrate: Derivative(Y(x, y), x) = 0  ->  Y(x, y) = F1(y)
      integrate: Derivative(F1(y), (y, 2)) = 0  ->  F1(y) = c2 + c3*y
    ansatz: degree 1, functions [], [] monomials, 2 unknowns
      0 equations -> 0 conditions (); rank 0 -> 2 solutions (... s)
    -> 2 = dimension: done
    result: 2 generators of dimension 2, complete
    [(0, 1), (y, y)]

The position in the list matters: a step comes into play only when the steps before it do
not change the state. A step of your own may also replace the ansatz at the end.
`reduce_determining_equations` runs the default steps without the ansatz and returns the
state, what remains to be solved; `ansatz_generators` is the ansatz alone.

### Invariants and canonical coordinates of a generator

For a given generator, `invariants` solves its characteristic system,
`canonical_coordinates` gives the invariants `r` and `s` with `X s = 1` (in `(r, s)` the
generator is the translation `d/ds`), and `differential_invariants` the invariants of its
prolongation up to a given order, for ODEs and PDEs: for a scalar ODE `r, ds/dr, d²s/dr², ...`,
in which an invariant ODE has one order less. The general scaling, where SymPy's `pdsolve`
gives up:

    >>> from delierium import canonical_coordinates, differential_invariants, invariants
    >>> a, b, u = symbols("a b u")
    >>> x = Symbol("x")
    >>> print(canonical_coordinates((a * x, b * u), [x, u]))
    ([u/x**(b/a)], log(x)/a)
    >>> y = Function("y")(x)
    >>> print(differential_invariants((0, Symbol("y")), y, x, 1))
    [x, Derivative(y(x), x)/y(x)]

### Point transformations of an ODE

`transform_ode` rewrites an ODE in new variables u = σ(x, y), v = ρ(x, y), and
`back_transform` takes the solutions of the new ODE back to x and y (MathLie's
`CanonicalRepresentation` and `BackTrafoCanonical`). In the canonical coordinates of the
scaling, Euler's equation becomes v'' = 0:

    >>> from delierium import back_transform, integrate_ode, transform_ode
    >>> (r,), s = canonical_coordinates((x, Symbol("y")), [x, Symbol("y")])
    >>> u = Symbol("u")
    >>> v = Function("v")(u)
    >>> euler = x**2 * diff(y, x, 2) - x * diff(y, x) + y
    >>> print(transform_ode(euler, y, (s, r), v))
    Derivative(v(u), (u, 2))
    >>> print(back_transform(integrate_ode(diff(v, u, 2), v, u), (s, r), y, v))
    [Eq(y(x), x*(C1 + C2*log(x)))]

### Similarity reduction

`similarity_reduction` reduces a PDE (or a system) by a given generator: the invariant
solutions `u = F(zeta)` satisfy a PDE in one independent variable less, for two variables an
ODE. KdV by its travelling waves:

    >>> from delierium import similarity_reduction
    >>> c, t = symbols("c t")
    >>> u = Function("u")(x, t)
    >>> r = similarity_reduction(diff(u, t) + u * diff(u, x) + diff(u, x, 3), (c, 1, 0), u, [x, t])
    >>> print(r.ansatz, r.equations)
    [Eq(u(x, t), F(-c*t + x))] [-c*Derivative(F(zeta), zeta) + F(zeta)*Derivative(F(zeta), zeta) + Derivative(F(zeta), (zeta, 3))]

### Integration of ODEs

`integrate_ode` solves a scalar ODE by its symmetries: it reduces the order by one generator
at a time, in canonical coordinates, as long as the other symmetries go down to the reduced
equation, and integrates back by quadratures. An ODE of order n with an n-dimensional
solvable symmetry algebra is solved completely; `reduce_order` is the single step.
y''' = y''²/y' by the translations and the scaling of x:

    >>> from delierium import integrate_ode
    >>> y = Function("y")(x)
    >>> print(integrate_ode(diff(y, x, 3) - diff(y, x, 2) ** 2 / diff(y, x), y, x, [(1, 0), (0, 1), (x, 0)]))
    [Eq(y(x), C1*exp((-C2 + x)/C1) + C3)]

What it does:

* It reduces first by a generator spanning a one-dimensional ideal of the algebra, so that
  all the other symmetries go down to the reduced ODE; without one, only those normalizing
  the generator chosen go down.
* Without generators it takes those of `lie_symmetries`; for a first-order ODE first the
  `inherited_symmetries`, much faster than the ansatz for its infinite algebra (59 of the 70
  first-order ODEs of the catalogue solved instead of 32).
* When the symmetries run out, a first order ODE is left to dsolve's fast methods; an ODE of
  higher order raises `NotImplementedError`.
* Solutions are equations with constants C1, ..., Cn, solved for y where possible;
  integrals that SymPy does not evaluate (or that are too large to try) stay unevaluated.
* Where a first integral cannot be solved for the derivative, the solution is a
  `ParametricSolution` x(p), y(p); y'' = f(y'):

      >>> f = Function("f")
      >>> print(integrate_ode(diff(y, x, 2) - f(diff(y, x)), y, x, [(1, 0), (0, 1)]))
      [ParametricSolution(parameter=p, x=C1 + Integral(1/f(_rho), (_rho, p)), y=C2 + Integral(_rho/f(_rho), (_rho, p)))]

* A first-order ODE with y' in an arbitrary function: Clairaut's equation, and one where the
  solution is a curve x(p, q), y(p, q) with a `relation` between the parameters p and q
  (`second`), which holds C1. Where a root is taken, one branch is returned; singular
  solutions, like the envelope of Clairaut's lines, are not:

      >>> g = Function("g")
      >>> print(integrate_ode(y - x * diff(y, x) - f(diff(y, x)), y, x))
      [Eq(y(x), C1*x + f(C1))]
      >>> (curve,) = integrate_ode(x - f(diff(y, x)) * g(x * diff(y, x) - y), y, x)
      >>> print(curve.x, "|", curve.y)
      f(p)*g(q) | p*f(p)*g(q) - q
      >>> print(curve.relation)
      Eq(-Integral(f(_rho), (_rho, p)) + Integral(1/g(_rho), (_rho, q)), C1)

* A second-order ODE with arbitrary functions: where all arguments of F are constant on the
  solutions, a relation with F between x, y and the two constants (here all functions y with
  y''' = 0), else two quadratures with an argument as the new variable. Both branches where
  y' is a square root, one of other roots, without singular solutions:

      >>> F = Function("F")
      >>> first, second = diff(y, x), diff(y, x, 2)
      >>> ode = F(second, x * second - first, 2 * y * second - first**2)
      >>> print(integrate_ode(ode, y, x))
      [Eq(F(C1, C2, 2*C1*y(x) - (C1*x - C2)**2), 0)]
      >>> print(integrate_ode(second - f(y) * first**2 - g(x) * first, y, x)[0].rhs)
      C2

  The same methods solve ODEs with known functions like sinh(y)**n as special cases,
  without the search for symmetries; the solution may contain integrals:

      >>> from sympy import log
      >>> n = Symbol("n")
      >>> for solution in integrate_ode(second - log(y) ** n, y, x):
      ...     print(solution)
      Eq(x, C2 + Integral(1/sqrt(2*C1 + 2*Integral(log(_rho)**n, (_rho, _rho))), (_rho, y(x))))
      Eq(x, C2 + Integral(-1/sqrt(2*C1 + 2*Integral(log(_rho)**n, (_rho, _rho))), (_rho, y(x))))

* `partial=True`, for a linear ODE whose general solution is not found or takes too long: a
  `PartialSolution` with the solutions known, the equation of lower order that remains, and
  its unknown u in terms of y. If no solution is known but an integrating factor is: the
  equation integrated once, in y, with C1 on the right side. No general solution is
  searched for; `integrate_ode` may solve the remaining equation. With f arbitrary:

      >>> f = Function("f")(x)
      >>> (found,) = integrate_ode(diff(y, x, 3) + f * (x * diff(y, x) - y), y, x, partial=True)
      >>> print(found.solutions, found.substitution)
      (x,) Eq(u(x), Derivative(y(x), x) - y(x)/x)

  Also for a second-order ODE with arbitrary functions that is not linear: if no general
  solution is found, the equation of first order that remains, in u(x) or in u(s) with s in
  `variable`, or in y with C1 for an exact ODE. x, y and y' are taken as positive where a
  root is taken:

      >>> f, g = Function("f"), Function("g")
      >>> (found,) = integrate_ode(second - f(y / x) / x, y, x, partial=True)
      >>> print(found.equation, found.variable, found.substitution, sep="\n")
      Eq(Derivative(u(s), s), f(s)/(-s + u(s)))
      Eq(s, y(x)/x)
      Eq(u(s), Derivative(y(x), x))
      >>> (found,) = integrate_ode(second + f(x) * first + diff(f(x), x) * y + y * first, y, x, partial=True)
      >>> print(found.equation)
      Eq(f(x)*y(x) + y(x)**2/2 + Derivative(y(x), x), C1)

  And for a nonlinear ODE of order three or more: the equation of one order less, for example
  in u = y' as a function of s = y where x does not occur, or in u = x y' - y:

      >>> (found,) = integrate_ode(diff(y, x, 3) - f(y), y, x, partial=True)
      >>> print(found.equation, found.substitution, found.variable, sep="\n")
      Eq(-f(s) + u(s)**2*Derivative(u(s), (s, 2)) + u(s)*Derivative(u(s), s)**2, 0)
      Eq(u(s), Derivative(y(x), x))
      Eq(s, y(x))

  If only y + g(x) occurs besides the derivatives, s is y + g(x) and u its derivative:

      >>> (found,) = integrate_ode(diff(y, x, 3) - f(y + x**2), y, x, partial=True)
      >>> print(found.variable, found.substitution, sep="\n")
      Eq(s, x**2 + y(x))
      Eq(u(s), 2*x + Derivative(y(x), x))

  With a quadratic q(x) in the coefficients, such as q² y‴ = f(y/q), s is y/q and
  u = q s′:

      >>> q = x**2 + 1
      >>> (found,) = integrate_ode(q**2 * diff(y, x, 3) - f(y / q), y, x, partial=True)
      >>> print(found.equation, found.variable, sep="\n")
      Eq(-f(s) + u(s)**2*Derivative(u(s), (s, 2)) + u(s)*Derivative(u(s), s)**2 + 4*u(s), 0)
      Eq(s, y(x)/(x**2 + 1))

  With x y, x² y, ... or xᵐ exp(y) in place of y:

      >>> ode = x * diff(y, x, 3) + 3 * diff(y, x, 2) - f(x * y)
      >>> (found,) = integrate_ode(ode, y, x, partial=True)
      >>> print(found.equation, found.substitution, found.variable, sep="\n")
      Eq(-f(s) + u(s)**2*Derivative(u(s), (s, 2)) + u(s)*Derivative(u(s), s)**2, 0)
      Eq(u(s), x*Derivative(y(x), x) + y(x))
      Eq(s, x*y(x))

  Where no such reduction exists, or where they lower the order further: first integrals by
  integrating factors, repeated as long as there is one. The equation left is one in y with
  the constants C1, C2, ...; y y⁗ − y″² = eˣ is of second order afterwards:

      >>> from sympy import exp
      >>> fourth = diff(y, x, 4)
      >>> (found,) = integrate_ode(y * fourth - second**2 - exp(x), y, x, partial=True)
      >>> print(found.equation, found.substitution)
      Eq(-C1*x + y(x)*Derivative(y(x), (x, 2)) - exp(x) - Derivative(y(x), x)**2, C2) None

  For 2 y' y‴ - 3 y″² = f(x) y'² + g(y) y'⁴ (Schwarzian derivatives) the two linear equations
  that remain, with the general solution in terms of their solutions u1, u2 and w1, w2:

      >>> left = 2 * first * diff(y, x, 3) - 3 * second**2
      >>> (found,) = integrate_ode(left - f(x) * first**2 - g(y) * first**4, y, x, partial=True)
      >>> print(found.equation, found.second, found.substitution, sep="\n")
      Eq(f(x)*u(x)/4 + Derivative(u(x), (x, 2)), 0)
      Eq(-g(s)*w(s)/4 + Derivative(w(s), (s, 2)), 0)
      Eq(w1(y(x))/w2(y(x)), (C1*u1(x) + u2(x))/(C2*u1(x) + C3*u2(x)))

  Where the derivative of the ODE is linear, y y″ and y‴ y′ among its terms, this linear equation
  gives the solution, its constants related by the ODE; if it is not solved, `partial=True`
  returns it:

      >>> ode = 2 * y * second - first**2 + 4
      >>> print(integrate_ode(ode, y, x)[0].rhs)
      C1 + C2*x + x**2*(C2 - 2)*(C2 + 2)/(4*C1)
      >>> (found,) = integrate_ode(2 * y * second - first**2 + f(x) * y**2 + 1, y, x, partial=True)
      >>> print(found.equation)
      Eq(f(x)*Derivative(y(x), x) + y(x)*Derivative(f(x), x)/2 + Derivative(y(x), (x, 3)), 0)

* `lie_solve(ode, y)` integrates second and third order ODEs by the canonical form of their
  symmetry class (Schwarz ch. 7); `integrate_ode` uses it for algebras that are not
  solvable (sl(2), sl(3)) and when the generators fail.
* `reduce_order(ode, X, y, x, others)` is one step: an `OrderReduction` with the reduced
  ODE, the canonical coordinates r and s of X, and the symmetries that go down.

Of the 238 scalar ODEs with generators in the catalogue, 157 are solved.

### Branches of an ODE and the Thomas decomposition

An ODE of degree > 1 in its highest derivative has branches. `lie_symmetries` of the whole
equation gives the symmetries common to all of them; `branch_symmetries` splits it by the
differential Thomas decomposition and gives each branch with its inequations and its own
symmetries:

    >>> from delierium import branch_symmetries, lie_symmetries
    >>> y = Function("y")(x)
    >>> ode = (diff(y, x, 2) - y) * (diff(y, x, 2) + y)
    >>> for b in branch_symmetries(ode, y, x):
    ...     print(b.kind, b.equations, b.inequations, b.symmetries.dimension)
    ode [-y(x) + Derivative(y(x), (x, 2))] [] 8
    ode [y(x) + Derivative(y(x), (x, 2))] [y(x)] 8
    >>> lie_symmetries(ode, y, x).dimension
    2

Kamke 6.237, a² y''² - 2 a x y'' + y' = 0: the generic branch needs y' ≠ x² and a ≠ 0, while
y' = x² is a solution only for a = 1/2.

`differential_thomas_decomposition` does the same for systems of polynomial PDEs with
inequations: disjoint simple systems, each Janet-involutive (Bächler et al. 2012). The
heat equation and the Cole-Hopf transformation η ζ = η_x (Example 3.8 there):

    >>> from delierium import differential_thomas_decomposition
    >>> t = Symbol("t")
    >>> eta, zeta = Function("eta")(x, t), Function("zeta")(x, t)
    >>> heat = diff(eta, t) + diff(eta, x, 2)
    >>> for s in differential_thomas_decomposition(
    ...     [heat, eta * zeta - diff(eta, x)], [eta], functions=[zeta, eta]
    ... ):
    ...     print(s)
    {eta(x, t)*zeta(x, t)**2 + eta(x, t)*Derivative(zeta(x, t), x) + Derivative(eta(x, t), t) = 0, -eta(x, t)*zeta(x, t) + Derivative(eta(x, t), x) = 0, eta(x, t) != 0}

The independent variables are the coefficient field (never split on), the other symbols
parameters, which are; `thomas_decomposition` is the algebraic counterpart.

### Linearization of ODEs

`is_linearizable` decides whether a point transformation t = ψ(x, y), u = φ(x, y) maps an ODE to
a linear one, from the dimension of its symmetry algebra and its derived algebra;
`linearizing_system` gives the conditions on φ and ψ, split by the differential Thomas
decomposition (Lyakhov, Gerdt, Michels 2020). y'' + y'²/y = 0 is u'' = 0 for u = y²:

    >>> from delierium import is_linearizable, linearizing_system
    >>> is_linearizable(diff(y, x, 2) + diff(y, x) ** 2 / y, y, x)
    True
    >>> is_linearizable(diff(y, x, 2) - y**2, y, x)
    False
    >>> linearizing_system(diff(y, x, 2) - y**2, y, x)
    []

With parameters the systems contain the conditions under which the ODE is linearizable.

### Linear differential operators

`LinearOperator` holds L = a_0 + a_1 D + ... + a_n D^n with coefficients rational in x:
products (composition), right division, `gcrd` (the common solutions), `lclm` (the
smallest operator with the solutions of both), `rational_solutions` and `right_factors`
(the D - w, w rational, of the solutions y = exp(int w dx)) (Schwarz, Algorithms 2.1,
2.2, 2.9, 2.10):

    >>> from delierium import LinearOperator
    >>> L = LinearOperator.from_ode(x**2 * diff(y, x, 2) - 2 * y, y)
    >>> print(L.rational_solutions())
    [1/x, x**2]
    >>> print(LinearOperator((-1, 1), x).lclm(LinearOperator((-1 / x, 1), x)).ode(y))
    -x*Derivative(y(x), x)/(x - 1) + Derivative(y(x), (x, 2)) + y(x)/(x - 1)
    >>> print([F.ode(y) for F in LinearOperator((-1 - x**2, 0, 1), x).right_factors()])
    [-x*y(x) + Derivative(y(x), x)]

`loewy` decomposes an operator of order 1, 2 or 3 into its Loewy components, each the
`lclm` of irreducible operators; here (D + 1) o (D^2 - x), with Airy's operator:

    >>> airy = LinearOperator((-x, 0, 1), x)
    >>> for factors in (LinearOperator((1, 1), x) * airy).loewy():
    ...     print([F.ode(y) for F in factors])
    [y(x) + Derivative(y(x), x)]
    [-x*y(x) + Derivative(y(x), (x, 2))]

### Optimal systems (experimental)

`optimal_system` lists one generator of every class of one-dimensional subalgebras under the
adjoint action, so that similarity reductions by them give every invariant solution once
(up to symmetries). The symmetries `d/dx`, `d/dt`, `t d/dx + d/du`, `x d/dx + 3 t d/dt - 2 u d/du`
of the KdV equation:

    >>> from delierium import LieAlgebra
    >>> x, t, u = symbols("x t u")
    >>> kdv = LieAlgebra([[1, 0, 0], [0, 1, 0], [t, 0, 1], [x, 3 * t, -2 * u]], [x, t, u])
    >>> kdv.optimal_system().representatives
    [X1, X2, X3, X2 + X3, X2 - X3, X4]

The classes are found level by level along a chain of ideals; equivalent candidates are
merged numerically, and invariants show where two representatives are not equivalent (pairs
they do not separate are in `unseparated`).

### Janet bases of linear systems

`JanetBasis` takes a list of linear homogeneous PDEs, the unknown functions and the
variables (highest first), and optionally a ranking (`Mgrevlex`, the default, `Mgrlex`,
`Mlex`). Schwarz's system (2.25):

    >>> from sympy import symbols
    >>> from delierium import JanetBasis
    >>> x, y = symbols("x y")
    >>> z = Function("z")(x, y)
    >>> w = Function("w")(x, y)
    >>> g1 = diff(z, y, y) + diff(z, y) / (2 * y)
    >>> g2 = diff(w, x, x) + 4 * diff(w, y) * y**2 - 8 * y**2 * diff(z, x) - 8 * w * y
    >>> g3 = diff(w, x, y) - diff(z, x, x) / 2 - diff(w, x) / (2 * y) - 6 * y**2 * diff(z, y)
    >>> g4 = diff(w, y, y) - 2 * diff(z, x, y) - diff(w, y) / (2 * y) + w / (2 * y**2)
    >>> janet = JanetBasis([g2, g3, g4, g1], (w, z), (x, y))
    >>> for e in janet.S:
    ...     print(e)
    D(z(x, y), y)
    D(z(x, y), x) + (1/(2*y)) * w(x, y)
    D(w(x, y), y) + (-1/y) * w(x, y)
    D(w(x, y), x)
    >>> janet.rank()
    2
    >>> print(janet.parametric_derivatives())
    [w(x, y), z(x, y)]
    >>> print(janet.principal_derivatives(1))
    [Derivative(w(x, y), x), Derivative(w(x, y), y), Derivative(z(x, y), x), Derivative(z(x, y), y)]

`rank()` is `oo` if there are infinitely many parametric derivatives. `assumed_nonzero()`
lists the factors the computation divided by: where one of them vanishes, for special
values of parameters or on singular lines, the Janet basis may differ.
`parameter_conditions()` gives these special cases of the parameters.

### Pictures

`delierium.visualization` needs matplotlib (`delierium[plot]`) and is not imported by
`import delierium`:

    from delierium.visualization import staircase, vector_fields, ode_solutions, animate_flow

    staircase(janet)                                  # leading, principal, parametric derivatives
    curves = ode_solutions(ode, y)                    # solution curves of an ODE
    vector_fields([("1", "0"), ("x", "-y")], symbols("x y"), curves)
    animate_flow(("x", "-y"), symbols("x y"), curves) # in Jupyter: HTML(_.to_jshtml())

For example, y'' + y = 1/y**3 (Ibragimov, Selected Works I, Example 21.12) with its three
generators and some of its solution curves:

    x = symbols("x")
    y = Function("y")(x)
    ode = y.diff(x, 2) + y - 1/y**3
    box = (-2, 2, 0.2, 2.5)
    vector_fields(lie_symmetries(ode, y, x).generators(), symbols("x y"),
                  ode_solutions(ode, y, box=box), box=box)

![Generators and solution curves of y'' + y = 1/y**3](visualization.png)

A generator is a tuple of its components, the independent variables first: `("x", "-y")` is
`x d/dx - y d/dy`. In 3 coordinates the panels are 3D (`axes=(0, 1, 2)`); with more,
`projections` puts several 2D and 3D projections side by side, the other coordinates held
at `fixed` or at their number in `values`:

    x, t, u = symbols("x t u")
    vector_fields([("1", "0", "0"), ("x", "2*t", "0")], [x, t, u], axes=(0, 1, 2),
                  ranges=[(-2, 2), (0.1, 2), (-2, 2)])
    vector_fields(generators, symbols("x1:5"), projections=[(0, 1, 2), (0, 1, 3), (0, 2)])

# The package

The public interface is what `delierium` exports; `help(delierium)` lists it:

* everything at once: `lie_symmetries` (determining equations, Janet basis, dimension,
  assumptions, algebra, `verify()`, `generators()`, `symmetry_class()`: Schwarz's symmetry
  class of a second or third order ODE, from the Janet basis)
* the branches of an ODE of degree > 1 in its highest derivative, with their inequations and
  symmetries: `branch_symmetries`, `Branch`
* the solver of the determining equations: the module `delierium.solve`
  (`solve_determining_equations`, `SolverState`, `default_steps`, `integrate_one_term`,
  `solve_linear_ode`, `solve_euler_ode`, `ansatz`, `run_steps`,
  `reduce_determining_equations`, `ansatz_generators`, `candidate_functions`, `linearly_independent`)
* determining equations: `overdetermined_system_ode`, `overdetermined_system_odes`,
  `overdetermined_system_pde`, `overdetermined_system_pdes`, `prolongation`, `make_infinitesimal`, `create_infinitesimals`,
  `determining_janet_basis`; checks: `verify_symmetry`, `verify_symmetries`
* symmetry algebras: `symmetry_algebra`, `LieAlgebra` (`type()`, ...), `scaling_symmetries`
* a given generator: `invariants`, `canonical_coordinates`, `differential_invariants`,
  `similarity_reduction`
* canonical forms of second and third order ODEs (Schwarz ch. 6; all second order classes,
  third order S^3_1, S^3_{2,1}, S^3_{2,2}, S^3_{4,5}, S^3_6, S^3_7):
  `canonical_form`, `CanonicalForm`
* point transformations of an ODE: `transform_ode`, `back_transform`
* linear differential operators: `LinearOperator`
* integration of ODEs: `integrate_ode`, `lie_solve`, `ParametricSolution`, `PartialSolution`,
  `reduce_order`, `OrderReduction`
* optimal systems (experimental): `optimal_system`, `OptimalSystem`, `adjoint_matrix`,
  `adjoint_invariants`
* group classification: `group_classification`, `classify`; `thomas_decomposition`
* differential Thomas decomposition of polynomial PDE systems with inequations:
  `differential_thomas_decomposition`, `DifferentialSystem`
* Janet bases: `JanetBasis` (with `rank`, `parametric_derivatives`, `principal_derivatives`,
  `type`, `assumed_nonzero`, `parameter_conditions`, `representation`),
  `janet_basis_from_ode`, `janet_basis_from_odes`, `integrability_conditions`, and checks
  against published bases: `is_janet_basis_of`, `is_janet_basis_of_ode`,
  `is_janet_basis_of_odes`
* rankings: `Context`, `Mgrevlex`, `Mgrlex`, `Mlex`
* the notation of Lie: `lie_form`, `ltf`, `lie_derivative_printer`
* operators: `euler_operator`, `frechet_derivative`, `adjoint_frechet_derivative`,
  `variational_derivative`
* pictures: the module `delierium.visualization`

### Tests and the symmetry catalogue

`tests/symmetry_catalog.py` is a catalogue of about 1040 ODEs, systems of ODEs and PDEs with
their known symmetries: Kamke's collection, the examples and exercises of textbooks
(Arrigo, Schwarz, Hydon, Baumann, Bluman and others), group classifications and benchmark
data sets. For each, the listed generators have to solve the determining equations and the
rank of their Janet basis has to be the dimension of the symmetry algebra.
`tests/test_schwarz_examples.py` checks the Janet bases printed in Schwarz's book, coefficients
included.

    uv run pytest                    # the fast tests, including the doctests of this README
    uv run pytest -m slow -n 3       # the whole catalogue, about 15 min with 3 workers

### Notebooks

* `notebooks/Catalogue_template.ipynb`: pick an equation of the catalogue by name (`NAME`),
  or give any ODE (`EQUATION = "y(x).diff(x, 2) - y(x).diff(x)**2/y(x)"`); its Janet basis,
  generators and pictures.
* `notebooks/Arrigo`, `Baumann`, `Schwarz`, `Khare-Timol`: the examples of these books and
  papers, in their order, built the same way.
* `notebooks/Backlund`: Bäcklund transformations (sine-Gordon, Liouville, Burgers, KdV), and
  the symmetries of their equations.

# Literature

* Werner M. Seiler: Involution. The Formal Theory of Differential Equations and its
  Applications in Computer Algebra, Springer Berlin 2010, ISBN 978-3-642-26135-0.
* Fritz Schwarz: Algorithmic Lie Theory for Solving Ordinary Differential Equations, CRC
  Press 2008, ISBN 978-1-58488-889-5.
* Fritz Schwarz: Loewy Decomposition of Linear Differential Equations, Springer Wien 2012,
  ISBN 978-3-7091-1687-6.
* Daniel J. Arrigo: Symmetry Analysis of Differential Equations, Wiley Hoboken/New Jersey
  2015, ISBN 978-1-118-72140-7.
* Gerd Baumann: Symmetry Analysis of Differential Equations with Mathematica, Springer New
  York Berlin Heidelberg 2000, ISBN 0-387-98552-2.
* Peter E. Hydon: Symmetry Methods for Differential Equations, Cambridge University Press
  2000.
* Erich Kamke: Differentialgleichungen. Lösungsmethoden und Lösungen.
* John Starrett: Solving Differential Equations by Symmetry Groups,
  https://www.researchgate.net/publication/233653257_Solving_Differential_Equations_by_Symmetry_Groups
* Alexey A. Kasatkin, Aliya A. Gainetdinova: Symbolic and Numerical Methods for Searching
  Symmetries of Ordinary Differential Equations with a Small Parameter and Reducing Its
  Order, https://link.springer.com/chapter/10.1007%2F978-3-030-26831-2_19
* Vishwas Khare, M. G. Timol: New Algorithm In SageMath To Check Symmetry Of Ode Of First
  Order,
  https://www.researchgate.net/publication/338388495_New_Algorithm_In_SageMath_To_Check_Symmetry_Of_Ode_Of_First_Order
* Peter J. Olver: Applications of Lie Groups to Differential Equations, Springer New York
  1993 (2nd ed., Graduate Texts in Mathematics 107).
* George W. Bluman, Stephen C. Anco: Symmetry and Integration Methods for Differential
  Equations, Springer New York 2002 (Applied Mathematical Sciences 154).
* George W. Bluman, Sukeyuki Kumei: Symmetries and Differential Equations, Springer New York
  1989 (Applied Mathematical Sciences 81).
* Nail H. Ibragimov (ed.): CRC Handbook of Lie Group Analysis of Differential Equations,
  Vol. 1, CRC Press 1994; Vol. 2, CRC Press 1995; Vol. 3, CRC Press 1996.
* Mir Sajjad Hashemi, Dumitru Baleanu: Lie Symmetry Analysis of Fractional Differential
  Equations, CRC Press 2020.
* Xiaorui Hu, Yuqi Li, Yong Chen: A direct algorithm of one-dimensional optimal system for
  the group invariant solutions, J. Math. Phys. 56 (2015) 053504, arXiv:1411.3797.
* Thomas Bächler, Vladimir Gerdt, Markus Lange-Hegermann, Daniel Robertz: Algorithmic Thomas
  decomposition of algebraic and differential systems, J. Symb. Comp. 47 (2012),
  arXiv:1108.0817.
* Vladimir P. Gerdt, Yuri A. Blinkov: Minimal involutive bases, Math. Comput. Simulation 45
  (1998); Janet-like monomial division, CASC 2005, LNCS 3718.
* Amir Hashemi: invbasis, Maple procedures for involutive bases,
  https://amirhashemi.iut.ac.ir/sites/amirhashemi.iut.ac.ir/files//file_basepage/invbasis.txt
* The papers, benchmarks and collections the symmetry catalogue is taken from are listed
  in `tests/symmetry_catalog.py`.

# License

MIT, see `LICENSE`.
