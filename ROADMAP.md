# Roadmap

Where delierium stands and where it goes next. Plans, not promises: the order follows what
users ask for and what the benchmarks show. Each item links its issue.

## Where it stands

delierium computes Lie point symmetries of ODEs, PDEs and systems (Janet bases of the
determining equations, the structure of the symmetry algebra without solving them), and uses
them: invariants, canonical coordinates, similarity reduction, optimal systems, linearization,
and the integration of ODEs. `integrate_ode` combines the symmetries with the transformations
of Polyanin and Zaitsev's handbook (Riccati, Abel, Emden-Fowler, linear equations in
elementary, Bessel and Whittaker functions). A catalogue of about 1350 equations from the
literature, cross-checked against other systems ([BENCHMARK.md](BENCHMARK.md)), and the 6281
ODEs of the handbook are the tests.

## Next

**Integration of ODEs** ([#218](https://github.com/tapir442/delierium/issues/218)) — more of
the handbook's 5876 ODEs (1393 solved and verified now):

* linear equations of Gauss hypergeometric type, and with trigonometric or hyperbolic
  coefficients
* the remaining Abel equations; nonlinear equations of order 2 and higher
* stepwise integration by a solvable symmetry algebra
  ([#43](https://github.com/tapir442/delierium/issues/43)); the linearizable equations of
  Kamke's group E ([#175](https://github.com/tapir442/delierium/issues/175))
* point transformations as a public tool, with the back transformation of solutions
  ([#192](https://github.com/tapir442/delierium/issues/192))
* a toolbox for linear ODEs: rational solutions, factorization, Loewy decomposition
  ([#23](https://github.com/tapir442/delierium/issues/23))

**Catalogue and benchmarks** — more sources
([#196](https://github.com/tapir442/delierium/issues/196),
[#187](https://github.com/tapir442/delierium/issues/187),
[#178](https://github.com/tapir442/delierium/issues/178),
[#225](https://github.com/tapir442/delierium/issues/225)), the entries that are still too
slow ([#176](https://github.com/tapir442/delierium/issues/176)), a comparison with
Borgqvist's symSys ([#177](https://github.com/tapir442/delierium/issues/177)).

## Later

**Beyond point symmetries** — contact symmetries
([#157](https://github.com/tapir442/delierium/issues/157)), nonclassical
([#24](https://github.com/tapir442/delierium/issues/24)) and potential symmetries
([#22](https://github.com/tapir442/delierium/issues/22)), generalized symmetries and
conservation laws ([#25](https://github.com/tapir442/delierium/issues/25)),
adjoint-symmetries and first integrals
([#46](https://github.com/tapir442/delierium/issues/46),
[#82](https://github.com/tapir442/delierium/issues/82)), λ-symmetries
([#155](https://github.com/tapir442/delierium/issues/155)), approximate symmetries
([#26](https://github.com/tapir442/delierium/issues/26)).

**The symmetry group itself** — subalgebras of higher dimension
([#191](https://github.com/tapir442/delierium/issues/191)), identification of algebras of
dimension > 4 ([#200](https://github.com/tapir442/delierium/issues/200)), discrete symmetries
([#45](https://github.com/tapir442/delierium/issues/45)), finite transformations and new
solutions from known ones ([#190](https://github.com/tapir442/delierium/issues/190)),
systems with constraints ([#226](https://github.com/tapir442/delierium/issues/226)).

## Research

Equivalence groups and group classification
([#156](https://github.com/tapir442/delierium/issues/156)), complete symmetry groups
([#159](https://github.com/tapir442/delierium/issues/159)), mappings between equations
([#47](https://github.com/tapir442/delierium/issues/47)), boundary value problems
([#49](https://github.com/tapir442/delierium/issues/49)), stochastic
([#189](https://github.com/tapir442/delierium/issues/189)), difference
([#152](https://github.com/tapir442/delierium/issues/152)) and fractional
([#87](https://github.com/tapir442/delierium/issues/87)) equations; an experimental port to
the Wolfram Language ([#230](https://github.com/tapir442/delierium/issues/230)).
