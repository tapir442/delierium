"""Symmetry classes of second and third order ODEs (#12).

The canonical groups of Schwarz, Algorithmic Lie Theory for Solving Ordinary
Differential Equations, Theorems 5.8, 5.13 and 5.16, and the classes of
Kamke's equations in his Appendix E (pp. 403-414; slow, run with -m slow).
"""

import pytest
from sympy import Rational, exp, symbols

from delierium import LieAlgebra, lie_symmetries
from delierium.symmetry_classes import symmetry_class

from .symmetry_catalog import CATALOG

u, v = symbols("x y")
c, a = Rational(3, 7), Rational(5, 3)

# (order, class): the canonical group in Schwarz's listing
CANONICAL = {
    (2, "S^2_{2,1}"): [(1, 0), (0, 1)],
    (2, "S^2_{2,2}"): [(0, 1), (u, v)],
    (2, "S^2_{3,1}"): [(1, 1), (u, v), (u**2, v**2)],
    (2, "S^2_{3,2}"): [(1, 0), (2 * u, v), (u**2, u * v)],
    (2, "S^2_{3,3}"): [(1, 0), (0, 1), (u, c * v)],
    (2, "S^2_{3,4}"): [(1, 0), (0, 1), (u, u + v)],
    (3, "S^3_1"): [(0, 1)],
    (3, "S^3_{2,1}"): [(1, 0), (0, 1)],
    (3, "S^3_{2,2}"): [(0, 1), (u, v)],
    (3, "S^3_{2,3}"): [(0, v), (0, 1)],
    (3, "S^3_{2,4}"): [(0, 1), (0, u)],
    (3, "S^3_{3,1}"): [(1, 1), (u, v), (u**2, v**2)],
    (3, "S^3_{3,2}"): [(1, 0), (2 * u, v), (u**2, u * v)],
    (3, "S^3_{3,3}"): [(1, 0), (0, 1), (u, c * v)],
    (3, "S^3_{3,4}"): [(1, 0), (0, 1), (u, u + v)],
    (3, "S^3_{3,5}"): [(1, 0), (0, 1), (0, v)],
    (3, "S^3_{3,6}"): [(1, 0), (0, 1), (0, u)],
    (3, "S^3_{3,7}"): [(0, exp(u)), (0, u * exp(u)), (1, 0)],
    (3, "S^3_{3,8}"): [(0, exp(u)), (0, 1), (1, 0)],
    (3, "S^3_{3,9}"): [(0, exp(u)), (0, exp(c * u)), (1, 0)],
    (3, "S^3_{3,10}"): [(1, 0), (0, 1), (u, v)],
    (3, "S^3_{4,1}"): [(1, 0), (0, 1), (0, v), (u, 0)],
    (3, "S^3_{4,2}"): [(1, 0), (u, 0), (0, v), (u**2, u * v)],
    (3, "S^3_{4,3}"): [(1, 0), (0, 1), (0, u), (u, c * v)],
    (3, "S^3_{4,4}"): [(1, 0), (0, 1), (0, u), (u, u**2 + 2 * v)],
    (3, "S^3_{4,5}"): [(0, 1), (0, u), (0, exp(u**2)), (0, v)],
    (3, "S^3_{5,1}"): [(0, 1), (0, u), (0, exp(u)), (0, v), (1, 0)],
    (3, "S^3_{5,2}"): [(0, 1), (0, exp(u)), (0, exp(a * u)), (0, v), (1, 0)],
    (3, "S^3_6"): [(1, 0), (0, 1), (u, 0), (0, v), (u**2, 0), (0, v**2)],
    (3, "S^3_7"): [(0, 1), (0, u), (0, u**2), (0, v), (1, 0), (u, 0), (u**2, 2 * u * v)],
}


@pytest.mark.parametrize(("order", "expected"), list(CANONICAL), ids=lambda k: str(k))
def test_canonical_groups(order, expected):
    algebra = LieAlgebra(CANONICAL[order, expected], [u, v])
    assert symmetry_class(order, algebra) == expected


def test_invalid():
    with pytest.raises(ValueError, match="orders 2 and 3"):
        symmetry_class(4, LieAlgebra([(1, 0)], [u, v]))
    # three translations-like fields of rank 1 are no symmetry algebra of a second order ODE
    with pytest.raises(ValueError, match="no symmetry class"):
        symmetry_class(2, LieAlgebra([(0, 1), (0, u), (0, u**2)], [u, v]))


# Schwarz, Appendix E: the tables on pp. 403, 411, 412
APPENDIX_E = {
    "trivial": "6.3 6.5 6.6 6.8 6.9 6.27 6.108 6.142 6.144 6.145 6.147 6.171 6.211 6.212",
    "S^2_1": "6.4 6.10 6.11 6.21 6.26 6.31 6.40 6.45 6.47 6.50 6.56 6.73 6.74 6.79 6.80 6.82 "
    "6.86 6.87 6.89 6.90 6.92 6.94 6.96 6.98 6.105 6.106 6.118 6.119 6.120 6.141 6.143 6.153 "
    "6.156 6.160 6.172 6.189 6.190 6.219 6.226 6.233 6.240 6.245",
    "S^2_{2,1}": "6.227 6.228 6.229 6.232 6.239 6.243",
    "S^2_{2,2}": "6.1 6.2 6.7 6.12 6.30 6.32 6.42 6.43 6.57 6.78 6.97 6.104 6.109 6.110 6.111 "
    "6.127 6.130 6.137 6.140 6.146 6.154 6.155 6.159 6.174 6.188 6.205 6.237",
    "S^2_{3,2}": "6.57 6.81 6.133 6.138 6.158 6.162 6.163 6.183 6.209 6.244",
    "S^2_{3,3}": "6.71",
    "S^2_8": "6.93 6.99 6.107 6.117 6.124 6.125 6.126 6.128 6.134 6.135 6.150 6.151 6.157 6.164 "
    "6.168 6.169 6.173 6.175 6.176 6.178 6.179 6.180 6.181 6.182 6.184 6.185 6.186 6.191 6.192 "
    "6.193 6.194 6.195 6.206 6.208 6.210 6.214",
    "S^3_{4,5}": "3.2 3.7 3.30 3.31 3.32 3.33 3.34 3.35 3.37 3.38 3.39 3.40 3.41 3.42 3.49 3.50 "
    "3.51 3.53 3.54 3.56 3.58 3.60 3.65 3.66 3.68 3.70 3.73 3.75 3.76 3.77",
    "S^3_{5,1}": "3.27 3.63 3.74",
    "S^3_{5,2}": "3.1 3.4 3.16 3.29 3.71",
    "S^3_7": "3.6 3.21 3.45 3.47 3.48 3.57 3.61 3.64 7.8 7.9",
    "S^3_1": "7.2 7.5 7.6",
    "S^3_{2,1}": "7.1",
    "S^3_{2,2}": "7.3 7.4 7.7",
    "S^3_{4,4}": "7.12",
    "S^3_6": "7.10 7.11",
}
# where Schwarz is wrong (the catalogue notes of the entries give the reasons); 6.57 is
# listed under S^2_{2,2} and S^2_{3,2}, its dimension is 2
CORRECTED = {
    "3.45": "S^3_{4,5}",  # dimension 4 (his listing, p. 414)
    "3.48": "S^3_{5,2}",  # w''' + a w = 0 for w = x**2 y
    "6.57": "S^2_{2,2}",
    "6.126": "S^2_{2,2}",  # dimension 2 (his listing)
    "6.243": "S^2_1",  # S^2_{2,1} only for b = 0
    "6.244": "S^2_{3,3}",  # a solvable algebra, l3,2(c = -1), not sl(2)
    "7.12": "S^3_{4,1}",  # sim(2): over C aff(1) + aff(1), l4,10
}
EXPECTED = {n: k for k, numbers in APPENDIX_E.items() for n in numbers.split()} | CORRECTED


def _kamke_entries():
    for entry in CATALOG:
        number = entry.name.removeprefix("Kamke ")
        if number in EXPECTED and len(entry.equations) == 1:
            yield pytest.param(entry, EXPECTED[number], id=entry.name)


@pytest.mark.slow
@pytest.mark.parametrize(("entry", "expected"), list(_kamke_entries()))
def test_appendix_e(entry, expected):
    indep, dep = entry.variables()
    assert (
        lie_symmetries(entry.parsed_equations()[0], dep[0], indep[0]).symmetry_class() == expected
    )


def test_appendix_e_coverage():
    """Every equation of the tables is in the catalogue."""
    assert len(list(_kamke_entries())) == 193
