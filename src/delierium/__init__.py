"""delierium: Lie point symmetries of differential equations with Janet bases.

The public interface is what this package exports (``from delierium import
...``):

* everything at once: lie_symmetries (a LieSymmetries object: determining
  equations, Janet basis, dimension, assumptions, algebra, verify(), and
  generators() by an ansatz, see delierium.solve)
* determining equations: overdetermined_system_ode, overdetermined_system_odes,
  overdetermined_system_pde, overdetermined_system_pdes, make_infinitesimal, create_infinitesimals,
  prolongation; verify_symmetry, verify_symmetries (a given generator
  substituted into them: VerificationResult); scaling_symmetries (by linear
  algebra on the exponents, without the determining equations)
* contact symmetries (infinitesimals that also depend on y') of an ODE of
  order 3 or higher: contact_symmetries (a ContactSymmetries object)
* Janet bases: JanetBasis, determining_janet_basis (of the determining
  equations; rank() is the dimension of the symmetry algebra),
  janet_basis_from_ode, janet_basis_from_odes,
  is_janet_basis_of, is_janet_basis_of_ode, is_janet_basis_of_odes,
  integrability_conditions, JanetType, and the result types LHDP, LHDPList
* group classification: classify (cases of a linear system with parameters,
  each with its Janet basis), group_classification (cases of the symmetries
  of a differential equation with parameters), Case
* symmetry algebras: symmetry_algebra (the Lie algebra of the point
  symmetries of a differential equation, from its determining equations
  without solving them)
* a given generator: invariants, canonical_coordinates (X = d/ds in them),
  differential_invariants (reduction of order of an ODE), similarity_reduction
  (a PDE in one independent variable less, the invariant solutions),
  SimilarityReduction
* integration of an ODE: integrate_ode (the general solution of a scalar ODE
  by quadratures along its symmetries), reduce_order (an ODE of one order
  less by one generator: OrderReduction)
* point transformations of an ODE: transform_ode (the ODE in new variables u, v(u),
  e.g. canonical coordinates), back_transform (its solutions in the old ones)
* algebraic Thomas decomposition: thomas_decomposition (polynomial equations
  and inequations split into simple systems with disjoint solutions),
  SimpleSystem; differential Thomas decomposition:
  differential_thomas_decomposition (polynomial PDEs and inequations split
  into Janet-involutive simple systems), DifferentialSystem
* linearization of ODEs by point transformations: is_linearizable (from the
  symmetry algebra), linearizing_system (the transformations, by the
  differential Thomas decomposition), generators_by_linearization (all 8
  generators of y'' = F from a commuting pair among some of them)
* linear differential operators: LinearOperator (product, right division,
  gcrd, lclm, rational solutions, right factors,
  Loewy decomposition)
* first-order ODEs and systems: inherited_symmetries (finitely many point
  symmetries from the differentiated equations, Sinkala's method)
* rankings: Context, Mgrevlex, Mgrlex, Mlex
* printing in the notation of Lie: ltf, lie_form, lie_derivative_printer
* Lie algebras: LieAlgebra (of generators, of a Janet basis of determining
  equations or from structure constants; commutator table, derived and lower
  central series, center, Killing form, type in Lie's classification up to
  dimension 4: LieAlgebraType), VectorField, NotClosedError
* optimal systems (experimental): optimal_system (one generator of every class
  of one-dimensional subalgebras under the adjoint action: OptimalSystem),
  adjoint_matrix, adjoint_invariants
* operators: euler_operator, frechet_derivative, adjoint_frechet_derivative,
  variational_derivative
* pictures: the module delierium.visualization (staircase diagrams of Janet
  bases, generators as vector fields, flows); it needs matplotlib
  (``pip install delierium[plot]``) and is not imported by ``import delierium``

The modules' ``__all__`` list in addition building blocks of the algorithms
(e.g. delierium.janet_basis.complete_system, delierium.multipliers.vec_multipliers);
they may change. Every other name is internal.

``delierium.__version__`` is the version of the installed package, from its
metadata; the only place it is written is ``pyproject.toml``.
"""

from importlib.metadata import version as _version

from .canonical_forms import CanonicalForm, canonical_form, transform_ode
from .classification import Case, classify, group_classification, symmetry_algebra
from .contact_symmetries import ContactSymmetries, contact_symmetries
from .derivative_operators import (
    adjoint_frechet_derivative,
    euler_operator,
    frechet_derivative,
    variational_derivative,
)
from .determining import (
    VerificationResult,
    determining_janet_basis,
    is_janet_basis_of_ode,
    is_janet_basis_of_odes,
    janet_basis_from_ode,
    janet_basis_from_odes,
    verify_symmetries,
    verify_symmetry,
)
from .differential_thomas import DifferentialSystem, differential_thomas_decomposition
from .first_order import inherited_symmetries
from .helpers import lie_derivative_printer, lie_form, ltf, make_infinitesimal
from .infinitesimals import (
    create_infinitesimals,
    overdetermined_system_ode,
    overdetermined_system_odes,
    overdetermined_system_pde,
    overdetermined_system_pdes,
    prolongation,
)
from .integration import (
    OrderReduction,
    ParametricSolution,
    PartialSolution,
    back_transform,
    integrate_ode,
    lie_solve,
    reduce_order,
)
from .invariants import canonical_coordinates, differential_invariants, invariants
from .janet_basis import (
    LHDP,
    JanetBasis,
    JanetType,
    LHDPList,
    LimitExceededError,
    Progress,
    integrability_conditions,
    is_janet_basis_of,
)
from .lie_algebra import LieAlgebra, NotClosedError, VectorField
from .lie_algebra_types import LieAlgebraType
from .linear_operators import LinearOperator
from .linearization import generators_by_linearization, is_linearizable, linearizing_system
from .matrix_order import Context, Mgrevlex, Mgrlex, Mlex
from .optimal_systems import OptimalSystem, adjoint_invariants, adjoint_matrix, optimal_system
from .reduction import SimilarityReduction, similarity_reduction
from .scaling import scaling_symmetries
from .symmetries import Branch, LieSymmetries, branch_symmetries, lie_symmetries
from .thomas import SimpleSystem, thomas_decomposition

__version__ = _version("delierium")

__all__ = [
    "LHDP",
    "Branch",
    "CanonicalForm",
    "Case",
    "ContactSymmetries",
    "Context",
    "DifferentialSystem",
    "JanetBasis",
    "JanetType",
    "LHDPList",
    "LieAlgebra",
    "LieAlgebraType",
    "LieSymmetries",
    "LimitExceededError",
    "LinearOperator",
    "Mgrevlex",
    "Mgrlex",
    "Mlex",
    "NotClosedError",
    "OptimalSystem",
    "OrderReduction",
    "ParametricSolution",
    "PartialSolution",
    "Progress",
    "SimilarityReduction",
    "SimpleSystem",
    "VectorField",
    "VerificationResult",
    "__version__",
    "adjoint_frechet_derivative",
    "adjoint_invariants",
    "adjoint_matrix",
    "back_transform",
    "branch_symmetries",
    "canonical_coordinates",
    "canonical_form",
    "classify",
    "contact_symmetries",
    "create_infinitesimals",
    "determining_janet_basis",
    "differential_invariants",
    "differential_thomas_decomposition",
    "euler_operator",
    "frechet_derivative",
    "generators_by_linearization",
    "group_classification",
    "inherited_symmetries",
    "integrability_conditions",
    "integrate_ode",
    "invariants",
    "is_janet_basis_of",
    "is_janet_basis_of_ode",
    "is_janet_basis_of_odes",
    "is_linearizable",
    "janet_basis_from_ode",
    "janet_basis_from_odes",
    "lie_derivative_printer",
    "lie_form",
    "lie_solve",
    "lie_symmetries",
    "linearizing_system",
    "ltf",
    "make_infinitesimal",
    "optimal_system",
    "overdetermined_system_ode",
    "overdetermined_system_odes",
    "overdetermined_system_pde",
    "overdetermined_system_pdes",
    "prolongation",
    "reduce_order",
    "scaling_symmetries",
    "similarity_reduction",
    "symmetry_algebra",
    "thomas_decomposition",
    "transform_ode",
    "variational_derivative",
    "verify_symmetries",
    "verify_symmetry",
]
