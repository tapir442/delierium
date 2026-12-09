"""BENCHMARK.md from the results in this directory (the run of 2026-11-28 against
delierium 2.7.2 + #121, refresh.sh, updated on 2026-12-06 against 2.10.0 + #181,
refresh-181.sh): a summary per tool and one paragraph per catalogue entry where a tool
differs from delierium.

    uv run python benchmarks/tool-comparison/report.py > BENCHMARK.md
"""

import collections
import json
import re
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

import beautify  # noqa: E402  # the layout (benchmarks/tool-comparison/beautify.py)
from sympy import Derivative, Function, Poly, Subs, Symbol, ode_order, sympify  # noqa: E402
from sympy.core.function import AppliedUndef  # noqa: E402

from tests.symmetry_catalog import CATALOG  # noqa: E402

CAT = {e.name: e for e in CATALOG}


def current_name(name):
    """The catalogue's name of an entry renamed after the tool runs (#178: D(...) for
    Derivative(...), the constant D as d)."""
    if name in CAT:
        return name
    for old, new in (("Derivative(", "D("), ("+ D H/", "+ d H/"), ("F = D H", "F = d H"), ("= D u_xx", "= d u_xx")):
        name = name.replace(old, new)
    return name


def load(name):
    path = HERE / name
    if not path.exists():
        return []
    rows = [json.loads(line) for line in open(path)]
    for r in rows:
        if isinstance(r.get("name"), str):
            r["name"] = current_name(r["name"])
    return rows


def by_name(rows):
    return {r["name"]: r for r in rows if "name" in r}


def listed(value):
    """A list stored as a list or as its str()."""
    if value in (None, "", "None"):
        return []
    if isinstance(value, list):
        return value
    try:
        return eval(value, {}, {})  # noqa: S307  # our own str() of a list of str
    except Exception:  # noqa: BLE001
        return [value]


# ---------------------------------------------------------------- equation features


def compound_function(e):
    """An arbitrary function of an expression, f(y/x)."""
    indep, dep = e.variables()
    return any(
        isinstance(f, AppliedUndef) and f not in dep
        and not all(a.is_Symbol or a in dep for a in f.args)  # f(y) is no expression
        for q in e.parsed_equations()
        for f in q.atoms(AppliedUndef)
    )


def divergence_form(e):
    """A derivative of something else than an unknown, (u**s u_x)_x."""
    _, dep = e.variables()
    return any(
        not (isinstance(d.expr, AppliedUndef) and d.expr in dep)
        for q in e.parsed_equations()
        for d in q.atoms(Derivative)
    )


def nonlinear_first_order(e):
    if e.kind != "ode":
        return False
    (x,), (y,) = e.variables()
    q = e.parsed_equations()[0]
    if ode_order(q, y) != 1:
        return False
    p = Symbol("p")
    try:
        return Poly(q.subs(y.diff(x), p), p).degree() >= 2
    except Exception:  # noqa: BLE001
        return True


def polynomial_of_degree_2(generator, coordinates):
    try:
        return all(
            Poly(sympify(c), *coordinates).total_degree() <= 2 for c in generator
        )
    except Exception:  # noqa: BLE001
        return False


# ---------------------------------------------------------------- paragraphs


def readable(e, dep=()):
    """e (an expression or its string) in the notation of the text: y'' for a derivative of
    an unknown of one variable, u_xt for several, f'(x) for an arbitrary function, ^ for
    powers, spaces for products."""
    if isinstance(e, str):
        try:
            e = sympify(e)
        except Exception:  # noqa: BLE001
            return e.replace("**", "^").replace("*", " ")
    names = {f.func for f in dep}
    one_variable = all(len(f.args) == 1 for f in dep)
    replacements = {}
    for sub in e.atoms(Subs):  # f'(y/x) as Subs(Derivative(f(xi), xi), xi, y/x)
        if isinstance(sub.expr, Derivative) and isinstance(sub.expr.expr, AppliedUndef):
            n = sum(k for _, k in sub.expr.variable_count)
            point = ", ".join(readable(p, dep) for p in sub.point)
            replacements[sub] = Symbol(f"{sub.expr.expr.func.__name__}{chr(39) * n}({point})")
    e = e.xreplace(replacements)
    replacements = {}
    for d in sorted(e.atoms(Derivative), key=lambda d: -len(str(d))):
        f = d.expr
        if not isinstance(f, AppliedUndef):
            # divergence form: the derivative of an expression, (u^2 u_x)_x
            inner = f"({readable(f, dep)})"
            if one_variable:
                replacements[d] = Symbol(inner + "'" * sum(k for _, k in d.variable_count))
            else:
                replacements[d] = Symbol(inner + "_" + "".join(str(v) * k for v, k in d.variable_count))
            continue
        name = f.func.__name__
        if len(f.args) == 1:
            n = sum(k for _, k in d.variable_count)
            text = name + ("'" * n if n <= 4 else f"^({n})")
            if f.func not in names:
                text += f"({readable(f.args[0])})"
        else:
            text = name + "_" + "".join(str(v) * k for v, k in d.variable_count)
        replacements[d] = Symbol(text)
    e = e.xreplace(replacements)
    e = e.xreplace({f: Symbol(f.func.__name__) for f in e.atoms(AppliedUndef) if f.func in names})
    text = str(e).replace("**", "^").replace("*", " ")
    return text


def readable_equation(e):
    _, dep = e.variables()
    return "; ".join(f"{readable(q, dep)} = 0" for q in e.parsed_equations())



def fmt_gen(g):
    if isinstance(g, (list, tuple)):
        return "(" + ", ".join(readable(c) for c in g) + ")"
    if isinstance(g, str) and g.startswith("("):
        try:
            return "(" + ", ".join(readable(c) for c in sympify(g)) + ")"
        except Exception:  # noqa: BLE001
            return readable(g)
    return readable(str(g))


def heading(e):
    name = e.name.replace("**", "^")
    # the name often has the equation already (y'' = 0, CRC 1, 10.5: u_t = ...)
    eq = "" if "=" in name else f" {readable_equation(e)};"
    return f"**{name}**.{eq} dimension {e.dimension}."


def paragraph(e, facts, cause):
    """An entry: its heading and facts, under the cause (title, explanation, detail); the
    detail is what is particular to the entry."""
    if isinstance(cause, str):
        cause = (cause, "", "")
    title, explanation, detail = cause
    detail = detail.replace("**", "^")
    return {"title": title, "explanation": explanation.replace("**", "^"),
            "text": f"{heading(e)} {facts}{' ' + detail if detail else ''}\n",
            # the section names the tool: "LIEPDE: dimension 0." as "dimension 0"
            "generic": table_row(e, re.sub(r"^[\w -]+: ", "", facts).rstrip(".")
                                 .replace("|", "\\|") or "–",
                                 detail.replace("|", "\\|") or "–")}


def table_row(e, *cells):
    """The cells of an entry's table row: name, equation, dimension, then cells."""
    name = e.name.replace("**", "^")
    eq = readable_equation(e).replace("|", "\\|")
    return [name.split(":")[0] if "=" in name else name, eq, str(e.dimension), *cells]


GENERIC = ["entry", "equation", "dimension", "result", "note"]


def grouped(paras, level="####", header=None):
    """The entries under their causes, the most frequent cause first."""
    if not paras:
        return ["None.\n"]
    groups = collections.defaultdict(list)
    explanations = {}
    for p in paras:
        groups[p["title"]].append(p["text"])
        if p["explanation"] and not explanations.get(p["title"]):
            explanations[p["title"]] = p["explanation"]
    out = []
    rows = collections.defaultdict(list)
    for p in paras:
        if p.get("row"):
            rows[p["title"]].append(p["row"])
    for title, texts in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        out.append(f"{level} {title} ({len(texts)})\n")
        if explanations.get(title):
            out.append(explanations[title] + "\n")
        members = [p for p in paras if p["title"] == title]
        if header and len(rows[title]) == len(texts):
            cols, body = header, rows[title]
            if cols[-1] == "note" and all(r[-1] == "–" for r in body):
                cols, body = cols[:-1], [r[:-1] for r in body]
        elif all("generic" in p for p in members):
            cols, body = GENERIC, [p["generic"] for p in members]
            # drop the note column where no entry has a note
            if all(r[-1] == "–" for r in body):
                cols, body = cols[:-1], [r[:-1] for r in body]
        else:
            out += texts
            continue
        lines = ["| " + " | ".join(cols) + " |", "|" + "---|" * len(cols)]
        lines += ["| " + " | ".join(r) + " |" for r in body]
        out.append("\n".join(lines) + "\n")
    return out


RAW_ABS = set()


def raw_has_abs(tool):
    out = set()
    for r in load(f"{tool}-raw.jsonl"):
        m = re.search(r"under investigation is :\s*(.*?)\$", r.get("output", ""), re.S)
        if m and "abs(" in m.group(1):
            out.add(r["name"])
    return out


FRACTIONAL = {
    "Kamke 7.8": "y = v**(-2) gives v''' = 0; the generators with y**(3/2) are missing",
    "Kamke 7.9": "the generators with y**(5/3) are missing",
    "Popovych, Ivanova 3.6g: f = 1/x, D = u**(-3/2), K = 1":
        "the scaling 3 x d/dx - 2 u d/du and x**2 e**t (d/dx - 2 u/x d/du) are missing",
    "Gungor Example 3.8, E(2)": "the rotation -y d/dx + x d/dy is missing",
    "Bluman-Kumei Exercise 4.3-10: Madelung fluid, V(x) = -x":
        "sqrt(v) in the equation; the generator with t**3 is missing",
    "Kamke 6.157": "x y**(5/3) d/dy is missing",
    "Nucci, Sanchini (45): linearizable third order equation":
        "the generators with u**(3/2) are missing (u = 4 v**(-2) linearizes it, as in Kamke 7.8)",
    "Hydon Example 5.8: y'''' = y'''**(4/3)": "the scaling x d/dx is missing",
}
# CRC entries with (...)**(3/2) of the derivatives (and sqrt(y') in L4;5 II)
FRACTIONAL_CRC = (
    "CRC 2, 8.16.1 (8.389):", "CRC 3, 8.2.2, L3;7:", "CRC 3, 8.2.2, L3;8 II:",
    "CRC 3, 8.2.2, L3;8 III:", "CRC 3, 8.2.2, L3;9:", "CRC 3, 8.2.2, L3;8 III (Lie):",
    "CRC 3, 8.3.3, L4;5 II:",
)
CRACK_RATIONAL = {
    "Kamke 6.186", "Kamke 6.195", "Bluman-Anco (3.413): y'' = 2 (x y' - y)(1 + y'**2)/(x**2 + y**2)",
}


DIMSYM_ABS_B = ("Lahno, Zhdanov, Magda I.2:", "Lahno, Zhdanov, Magda III.3:",
                "Lahno, Zhdanov, Magda III.4:")
TRIG_DEPENDENT = ("CRC 2, 18.1 case", "Gungor Example 4.5, sphere")
LABEL = {"reduce": "LIEPDE", "relie": "ReLie", "dimsym": "DIMSYM", "spde": "SPDE"}


def reduce_cause(tool, e, row, has_abs):
    """(title, explanation, detail) of a difference between a REDUCE package and delierium."""
    label = LABEL[tool]
    name = e.name
    if tool == "spde":
        if row["status"] == "same dimension":
            return ("Wrong eta components",
                    "SPDE (version of November 1986) computes wrong eta components in today's "
                    "REDUCE, by its own result(): y'' = 0 gives x**2 d/dx - x y d/dy instead of "
                    "+ x y d/dy. The dimension is right, the generators are not.", "")
        d, x = row.get("dimension"), e.dimension
        if str(d) == "infinite" or (str(d).isdigit() and isinstance(x, int) and int(d) > x):
            return ("Remaining conditions incomplete",
                    "SPDE's remaining conditions are incomplete, so it reports more generators "
                    "than there are (its wrong eta components enter too).", "")
        if e.name.startswith(("CRC 1, 12.4: w_tt = F(w_xx)", "Gabel et al. 6")):
            return ("Non-polynomial function of a derivative",
                    "SPDE splits the determining equations only by polynomial dependence on the "
                    "derivatives; with F(w_xx) or exp(3 atan(u_x)) its conditions are wrong.", "")
        params = sorted({str(sym) for q in e.parsed_equations() for sym in q.free_symbols}
                        - set(e.independent))
        if params:
            return ("Generators that depend on the parameters lost",
                    "SPDE solves the determining equations for generic values of the parameters "
                    "and loses the generators that depend on them: scalings whose exponents "
                    "combine the parameters, factors like exp(-b m t).",
                    "Parameters: " + ", ".join(params) + ".")
        return ("Generators lost", "SPDE's solution of the determining equations loses "
                "generators; not traced further.", "")
    if row.get("status") == "same dimension" and not row.get("wrong_generators") \
            and row.get("catalogue_not_in_span"):
        return ("Same span, not recognized by delierium",
                f"{label} gives e**(b x) and e**(-b x), the source cosh(b x) and sinh(b x): the "
                f"same span, but delierium's span check (LieAlgebra._coordinates_of) does not "
                f"rewrite the hyperbolic functions as exponentials (#202).", "")
    if tool == "dimsym" and name.startswith(DIMSYM_ABS_B):
        return ("abs(b) in the generators",
                "DIMSYM's generators contain sin(abs(b) x), e**(abs(b) x), ...: the same span "
                "as the published sin(b x), cosh(b x), ... for every real b. delierium takes "
                "abs(b) as a function of its own and rejects them.", "")
    if name in has_abs:
        return ("abs() from REDUCE's simplification",
                f"REDUCE simplifies the power of a product with a fractional exponent in the input "
                f"to an expression with abs(u1); abs breaks the scalings, and {label} finds only "
                f"those that survive it.", "")
    if name.startswith(TRIG_DEPENDENT):
        return ("Trigonometric functions of the dependent variables",
                f"sin, cos or cot of a dependent variable in the equation; {label} splits the "
                f"determining equations by them as independent functions (without "
                f"sin**2 + cos**2 = 1) and loses the rotations.", "")
    if name in FRACTIONAL or name.startswith(("CRC 1, 10.5: u_t = (u**(-4/3)", *FRACTIONAL_CRC)):
        detail = FRACTIONAL.get(
            name, "the generators with u**(-4/3) are missing" if name.startswith("CRC 1, 10.5")
            else "a power (...)**(3/2) of the derivatives; ReLie, also with CRACK, finds the "
            "generators too")
        return ("Fractional powers missed by CRACK",
                f"CRACK (used by {label}) misses generators with fractional powers of the "
                f"dependent variable or of a derivative; DIMSYM finds them with the same input.",
                detail[0].upper() + detail[1:] + ".")
    if name in CRACK_RATIONAL:
        return ("Rational generators missed by CRACK",
                f"{label}'s solver CRACK does not find all rational generators; DIMSYM, with the "
                f"same input, finds them.", "")
    if name.startswith("Bluman-Anco Exercise 3.5-3"):
        return ("Trigonometric functions taken as independent",
                f"The equation has cot(y) and sin(y) cos(y) (REDUCE writes sin(2 u1)/2). "
                f"{label} splits the determining equations by them as independent functions "
                f"(DIMSYM's log: 'found special function: cot(u(1)) ... cos(2*u(1))'), without "
                f"cot = cos/sin and sin**2 + cos**2 = 1, so its conditions are too strong; the "
                f"equation is linearizable, dimension 8.", "")
    if tool == "dimsym" and name.startswith("CRC 2, 9.8, soil water II.1, C = 0, B = A**2/4"):
        return ("abs(A) in the generators",
                "DIMSYM's generators contain abs(A); for every real A they are the published "
                "ones times +-4/A (cos is even, sin odd), so they are right. delierium's check "
                "takes abs(A) as a function of its own and rejects them.", "")
    if name.startswith("PINNacle HeatND"):
        return ("Infinite part of a linear PDE lost",
                f"For a linear PDE the generators phi d/du, phi any solution of the equation, "
                f"make the algebra infinite; {label} returns the finite part only.", "")
    if name.startswith("Gabel et al. 7"):
        return ("Free functions with too many arguments",
                "ReLie takes the arguments of its free functions from REDUCE's global list after "
                "CRACK (fargs), which still has the variables CRACK started with: it returns "
                "f_1(x, t), i.e. infinitely many generators; with f_1 = f_1(x) its own condition "
                "gives the 5.", "")
    if compound_function(e):
        return ("Arbitrary function of an expression",
                f"An arbitrary function of an expression (f(y/x), f(x y' - y), ...): {label} takes "
                f"it as an opaque operator of the variables, without the chain rule, and its "
                f"splitting by the jet variables is too strong.", "")
    if name.startswith("EqWorld ODE 3.47"):
        return ("Linearizable ODE, no symmetry found",
                "Linearizable (u = int exp(-int f dy) dy gives u'' = g(x) u'); LIEPDE finds no "
                "symmetry, ReLie (also CRACK) the right dimension; not traced further.", "")
    if name.startswith("Bruzon, Garrido, Recio (6): ZK with n = 1, m = q = -1/3"):
        if tool == "dimsym":
            return ("abs() in DIMSYM's own solution",
                    "DIMSYM solves the determining equations with e**(abs(s) y) (its log: 'found "
                    "special function: e**(abs(p4)*x(3))'), then requires e**(4 abs(s) y) and 1 "
                    "to be linearly independent and loses the two generators exp(+-2 s y) "
                    "(d/dy -+ 3 s (u + a) d/du).", "")
        return ("Fractional power (u + a)**(-1/3)",
                f"{label} multiplies the equation out with (u + a)**(17/3) and finds only the "
                f"translations; ReLie, also with CRACK, finds all six generators.", "")
    if tool == "dimsym" and name.startswith("Orhan (10): fin equation (k(y) y')' = h(y), h = c y**n"):
        return ("Determining equations left unsolved",
                "With the symbolic power y**n DIMSYM stops with four determining equations "
                "unsolved (its log: 'integrals left in'); the dimension of what it returns is 6, "
                "the equation is linearizable, dimension 8.", "")
    return ("Not traced", "", "")


def reduce_paragraphs(tool):
    rows = load(f"{tool}.jsonl")
    has_abs = raw_has_abs(tool)
    out = []
    for row in rows:
        e = CAT.get(row["name"])
        if e is None:
            continue
        wrong = listed(row.get("wrong_generators"))
        missing = listed(row.get("catalogue_not_in_span"))
        different = row["status"] == "different dimension"
        if not (different or wrong or (row["status"] == "same dimension" and missing)):
            continue
        facts = []
        if different:
            facts.append(f"{LABEL[tool]}: dimension {row.get('dimension')}.")
        elif wrong:
            pass  # the right dimension: the rejected generators say what is wrong
        if wrong:
            facts.append("Rejected: "
                         + ", ".join(fmt_gen(g) for g in wrong[:6])
                         + (" ..." if len(wrong) > 6 else "") + ".")
        if missing:
            facts.append("Missing: "
                         + ", ".join(fmt_gen(g) for g in missing[:6])
                         + (" ..." if len(missing) > 6 else "") + ".")
        if row.get("closed") in (False, "False"):
            facts.append("Not closed.")
        cause = reduce_cause(tool, e, row, has_abs)
        para = paragraph(e, " ".join(facts), cause)
        if cause[0] == "Wrong eta components":
            para["row"] = table_row(
                e, ", ".join(fmt_gen(g) for g in wrong[:3]) + (" ..." if len(wrong) > 3 else ""),
                ", ".join(fmt_gen(g) for g in missing[:3]) + (" ..." if len(missing) > 3 else "")
                or "–",
                "no" if row.get("closed") in (False, "False") else "yes")
        out.append(para)
    return rows, out


def status_table(rows, extra=None):
    c = collections.Counter(r.get("status", "?") for r in rows)
    lines = ["| result | entries |", "|---|---|"]

    def short(status):
        m = re.match(r"(.*arbitrary function of )(.*)", status)
        if not m:
            return status
        y = Function("y")(Symbol("x"))
        return m.group(1) + readable(m.group(2), [y] if "y(x)" in m.group(2) else [])

    for k, v in c.most_common():
        lines.append(f"| {short(k)} | {v} |")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- sections


def section_reduce(tool, title, intro):
    rows, paras = reduce_paragraphs(tool)
    text = [f"## {title}\n", intro + "\n", status_table(rows)]
    text.append(f"\n### Entries that differ ({len(paras)})\n")
    text += grouped(paras, header=["entry", "equation", "dimension", "rejected", "missing",
                                   "closed"])
    return "\n".join(text)


def mathlie_generator(g, e):
    """A MathLie generator (Mathematica InputForm) in the notation of the text."""
    sys.path.insert(0, str(HERE.parent))
    import mathlie_symmetries as ml  # noqa: PLC0415

    names = set(e.independent + e.dependent)
    names |= {str(sym) for q in e.parsed_equations() for sym in q.free_symbols}
    rename = {n: ml.safe(n) for n in names}
    try:
        return "(" + ", ".join(readable(ml.parse(c, rename)) for c in g) + ")"
    except Exception:  # noqa: BLE001
        return "(" + ", ".join(g) + ")"


def section_mathlie():
    rows = load("mathlie-compare.jsonl")
    raw = by_name(load("mathlie.jsonl"))
    out = []
    compared = 0
    status = collections.Counter()
    for row in rows:
        e = CAT.get(row["name"])
        if row.get("status") != "ok":
            status[row.get("status")] += 1
            continue
        if row.get("dimension") is None:
            status["remaining conditions not solvable for the comparison"] += 1
            continue
        compared += 1
        wrong = listed(row.get("wrong_generators"))
        missing = listed(row.get("catalogue_not_in_span"))
        same_dim = str(row.get("dimension")) == str(row.get("expected"))
        status["same dimension" if same_dim and not wrong else "different"] += 1
        if same_dim and not wrong and not missing:
            continue
        text = " ".join(" ".join(g) for g in listed(raw.get(e.name, {}).get("generators")))
        facts = [f"MathLie: dimension {row.get('dimension')}."]
        if wrong:
            gens = listed(raw.get(e.name, {}).get("generators"))
            facts.append("Rejected: " + ", ".join(
                mathlie_generator(gens[k], e) if k < len(gens) else str(k) for k in wrong) + ".")
        if missing:
            facts.append("Missing: "
                         + ", ".join(fmt_gen(g) for g in missing[:6]) + ".")
        params = sorted({str(sym) for q in e.parsed_equations() for sym in q.free_symbols}
                        - set(e.independent))
        if "Indeterminate" in text or "ComplexInfinity" in text:
            cause = ("Indeterminate in the generators",
                     "MathLie's generators contain Indeterminate or ComplexInfinity (from its "
                     "solution in hypergeometric functions), so they are no generators.", "")
        elif str(row.get("dimension")) == "infinite":
            cause = ("Too few conditions, infinite algebra",
                     "MathLie leaves too few conditions (xi, eta partly unresolved), so the "
                     "algebra comes out infinite.", "")
        elif params and e.kind == "pde" and missing:
            cause = ("Generators that depend on the parameters lost",
                     "MathLie solves the determining equations for generic values of the "
                     "parameters and misses the generators whose exponents or factors combine "
                     "them.", "Parameters: " + ", ".join(params) + ".")
        elif e.name.startswith("Bluman-Anco Exercise 3.5-3"):
            cause = ("Solutions of the determining equations lost",
                     "MathLie's determining equations are right (delierium's Janet basis of "
                     "them, from DeterminingEquations, has rank 8: the equation is "
                     "linearizable), but its solver returns xi = k1, eta = 0 only: it loses the "
                     "solutions of the system with trigonometric coefficients.", "")
        else:
            cause = ("Determining equations not solved completely",
                     "MathLie does not solve the determining equations completely; the "
                     "generators it returns are correct.", "")
        out.append(paragraph(e, " ".join(facts), cause))
    text = ["## MathLie (Mathematica)\n",
            "Baumann's MathLie 3.0 under Mathematica 15.0, one kernel per entry, 120 s and "
            "8 GB (`benchmarks/mathlie_symmetries.py`; MathLie and its output are not "
            "redistributed). MathLie does not take first order ODEs. Where free functions or "
            "unsolved conditions remain, the dimension is the rank of the remaining conditions "
            "in an elimination Janet basis; where that is not possible (unsolved linear ODEs, "
            "special functions) the entry is not compared.\n",
            "| result | entries |", "|---|---|",
            *[f"| {k} | {v} |" for k, v in status.most_common()], "",
            f"### Entries that differ ({len(out)})\n"]
    return "\n".join(text + grouped(out))


def section_symmgrp():
    rows = load("symmgrp.jsonl")
    out = []
    for row in rows:
        if row["status"] != "different dimension":
            continue
        e = CAT[row["name"]]
        cause = (
            ("One branch of y'",
             "The equation is of degree >= 2 in y'; symmgrp needs it solved for y' and takes one "
             "root, a first order ODE in solved form, whose algebra is infinite. The whole "
             "equation has a finite algebra (delierium works with the equation as given).", "")
            if nonlinear_first_order(e)
            else ("Not traced", "", "")
        )
        para = paragraph(e, f"symmgrp: dimension {row.get('dimension')}.", cause)
        para["row"] = table_row(e, str(row.get("dimension")))
        out.append(para)
    text = ["## symmgrp2020 (Maxima)\n",
            "Hereman's symmgrp2020.max (Champagne, Hereman, Winternitz) computes the "
            "determining equations; delierium computes their Janet basis, so the comparison "
            "is by dimension (`benchmarks/symmgrp_symmetries.py`, 120 s). symmgrp splits only "
            "polynomial dependence on the derivatives, so equations with sqrt(u'), exp(u_x), "
            "F(u_x) keep derivatives in its determining equations; those are not compared.\n",
            status_table(rows), f"\n### Entries that differ ({len(out)})\n"]
    return "\n".join(text + grouped(out, header=["entry", "equation", "dimension", "symmgrp"]))


DELI = "delierium 2.10.0 + #181"
EXTRAS = "sympy-extras fbca643a"  # master after 0.0.3, with the fixes of #71 and #72

DIVERGENCE = ("Divergence form",
              "The equation is in divergence form, e.g. (u^s u_x)_x as an unevaluated Derivative "
              "of a product; sympy-extras does not evaluate it and returns transformations that "
              "are no symmetries (Upabjojr/sympy-extras#71).", "")
EXTRAS_REGRESSION = ("Regression after 0.0.3",
                     "sympy-extras 0.0.3 accepts these generators, fbca643a rejects them; most "
                     "equations have an arbitrary function of a compound argument, e.g. "
                     "y'' = f(x + y) with (1, -1) (Upabjojr/sympy-extras#76).", "")
EXTRAS_BRANCH = ("One branch of y'",
                 "The equation is of degree >= 2 in y'; sympy-extras' generators and its check "
                 "are those of one branch only (Upabjojr/sympy-extras#72).", "")


def section_extras():
    rows = load("sympy-catalog.jsonl")
    tools = collections.defaultdict(dict)
    for r in rows:
        if r.get("tool"):
            tools[r["tool"]][r["name"]] = r
    detail = by_name(load("extras-detail.jsonl"))
    wrong_p, fewer_p, rejected_p = [], [], []
    for e in CATALOG:
        d = detail.get(e.name)
        g = tools["extras_gens"].get(e.name, {})
        flags = listed(g.get("ok")) if g.get("status") == "ok" else []
        rejected = [gen for gen, ok in zip(e.generators, flags) if ok in (False, "False")]
        if d and "error" not in d:
            if d["wrong"] or d["n"] > e.dimension:
                cause = (DIVERGENCE if divergence_form(e) else
                         EXTRAS_BRANCH if nonlinear_first_order(e) else ("Not traced", "", ""))
                k = len(d["wrong"])
                examples = ", ".join(fmt_gen(g) for g in d["wrong"][:2])
                facts = (f"sympy-extras: {d['n']} generator{'s' if d['n'] != 1 else ''}, {k} "
                         f"rejected" + (", e.g. " if k > 2 else ": ") + examples + ".")
                para = paragraph(e, facts, cause)
                para["row"] = table_row(e, str(d["n"]), str(k), examples + (" ..." if k > 2 else ""))
                wrong_p.append(para)
            elif d["n"] < e.dimension:
                indep, dep = e.variables()
                coords = [Symbol(v) for v in e.independent + e.dependent]
                outside = [g for g in e.generators if not polynomial_of_degree_2(g, coords)]
                facts = ("sympy-extras: no generators." if d["n"] == 0 else
                         f"sympy-extras: {d['n']} generator{'s' if d['n'] != 1 else ''}.")
                cause = ("Polynomial ansatz of degree <= 2",
                         "sympy-extras' ansatz has polynomials of degree <= 2 only, so it misses "
                         "the generators of higher degree or with other functions; the ones it "
                         "finds are correct. Where the published list has the missing generators, "
                         "they are named.",
                         ("Outside the ansatz: " + ", ".join(fmt_gen(g) for g in outside[:4])
                          + (" ..." if len(outside) > 4 else "") + "." if outside else ""))
                para = paragraph(e, facts, cause)
                para["row"] = table_row(
                    e, str(d["n"]),
                    ", ".join(fmt_gen(g) for g in outside[:3]) + (" ..." if len(outside) > 3 else "")
                    or "–")
                fewer_p.append(para)
        if rejected:
            cause = (("Simplification without assumptions",
                      "The residue has ((1 - x)/(1 + x))**A next to (1 + x)**(A + 2) "
                      "(1 - x)**(2 - A); it vanishes once the power is split, which holds on "
                      "-1 < x < 1, where c(x) is real (checked with x = (1 - q)/(1 + q), q > 0). "
                      "sympy-extras' `check_symmetry` simplifies without assumptions on x; "
                      "delierium checks locally, for positive bases.", "")
                     if e.name.startswith("Bluman-Anco (4.64)") else EXTRAS_REGRESSION)
            listed_gens = ", ".join(fmt_gen(g) for g in rejected)
            para = paragraph(e, "Rejected by `check_symmetry`: " + listed_gens + ".", cause)
            if not cause[2]:  # a detail of the entry needs the paragraph form
                para["row"] = table_row(e, str(len(e.generators)), str(len(rejected)), listed_gens)
            rejected_p.append(para)
    x = tools["extras"]
    finite = [e for e in CATALOG if isinstance(e.dimension, int)]
    ok = [e for e in finite if x.get(e.name, {}).get("status") == "ok"]
    same = sum(int(x[e.name]["n"]) == e.dimension for e in ok)
    text = ["## sympy-extras\n",
            f"{EXTRAS} (master after 0.0.3; `symmetries`, `check_symmetry`): explicit "
            "generators by a "
            "polynomial ansatz of total degree <= 2, so a lower bound of the dimension "
            "(`benchmarks/sympy_symmetries.py`, 60 s per task).\n",
            "| | entries |", "|---|---|",
            f"| finite catalogue entries answered | {len(ok)} of {len(finite)} |",
            f"| as many generators as the dimension | {same} |",
            f"| fewer, all correct (degree <= 2) | {len(fewer_p)} |",
            f"| wrong generators | {len(wrong_p)} |",
            f"| published generators rejected by `check_symmetry` | {len(rejected_p)} entries |",
            "", f"### Wrong generators ({len(wrong_p)})\n",
            *grouped(wrong_p, header=["entry", "equation", "dimension", "generators", "rejected",
                                      "examples of rejected"]),
            f"### Published generators rejected ({len(rejected_p)})\n",
            "sympy-extras' `check_symmetry` rejects published generators that delierium "
            "confirms.\n",
            *grouped(rejected_p, header=["entry", "equation", "dimension", "published",
                                         "rejected", "rejected generators"]),
            f"### Fewer generators than the dimension ({len(fewer_p)})\n",
            *grouped(fewer_p, header=["entry", "equation", "dimension", "sympy-extras",
                                      "published generators outside the ansatz"])]
    tot, rej, kparas = extras_kamke()
    text += ["### Kamke chapters 1 and 2\n",
             f"sympy-extras' generators of the first order ODEs, checked by {DELI}: "
             f"{tot} generators, {rej} rejected"
             + (", all in equations of degree >= 2 in y'.\n" if rej else
                " (0.0.2: 55, one branch of y', Upabjojr/sympy-extras#72, fixed in fbca643a).\n"),
             *(grouped(kparas, header=["entry", "equation", "generators", "rejected", "note"])
               if kparas else [])]
    return "\n".join(text)


TEXTBOOK = {"1.38", "1.52", "1.81", "1.188", "1.189", "1.204", "1.206", "1.213", "1.237", "1.640"}
NAN = {"1.161", "1.193"}


def kamke():
    sys.path.insert(0, str(HERE.parent))
    import sympy_symmetries as ss  # noqa: PLC0415

    return ss.kamke_first_order(ss.DEFAULT_KAMKE)


def old_generators(path, tool):
    import sympy  # noqa: PLC0415
    from sympy.functions.elementary.piecewise import ExprCondPair  # noqa: PLC0415

    namespace = vars(sympy) | {"ExprCondPair": ExprCondPair}
    out = {}
    for r in load(path):
        if r.get("tool") == tool and r.get("suite") == "kamke" and r.get("generators"):
            try:
                out[r["name"]] = [tuple(eval(c, namespace) for c in g) for g in r["generators"]]  # noqa: S307
            except Exception:  # noqa: BLE001
                out[r["name"]] = [tuple(str(c) for c in g) for g in r["generators"]]
    return out


def kamke_paragraph(name, eq, label, gens, flags, cause):
    rejected = [g for g, ok in zip(gens, flags) if ok in (False, "False")]
    eq = f"{readable(eq, [Function('y')(Symbol('x'))])} = 0"
    title, explanation, detail = cause
    text = (f"**Kamke {name}**. {eq}. {label}: "
            f"{len(flags)} generator{'s' if len(flags) != 1 else ''}, rejected: "
            + ", ".join(fmt_gen(g) for g in rejected[:4])
            + (" ..." if len(rejected) > 4 else "") + "."
            + (f" {detail.replace('**', '^')}" if detail else "") + "\n")
    row = [f"Kamke {name}", eq.replace("|", "\\|"), str(len(flags)),
           ", ".join(fmt_gen(g) for g in rejected[:3]) + (" ..." if len(rejected) > 3 else ""),
           detail.replace("**", "^") or "–"]
    return {"title": title, "explanation": explanation.replace("**", "^"), "text": text,
            "row": row}


def branch(tool, issue):
    return ("One branch of y'",
            f"The ODE is of degree >= 2 in y'; {tool} solves it for y' and uses one root, so its "
            f"generators are symmetries of one branch only, not of the equation ({issue}). "
            f"delierium works with the equation as given.", "")


def section_sympy():
    rows = load("sympy-catalog.jsonl")
    a = [r for r in rows if r.get("tool") == "sympy_all"]
    c = collections.Counter(r["status"] for r in a)
    K = kamke()
    gens = old_generators(HERE.parent / "sympy_symmetries-2026-09-30.jsonl", "sympy_best")
    cross = [r for r in load("cross-kamke-deli.jsonl") if r.get("tool") == "cross_deli"]
    paras, tot, rej = [], 0, 0
    for r in sorted(cross, key=lambda r: [int(t) for t in r["name"].split(".")]):
        if r.get("status") != "ok":
            continue
        flags = listed(r.get("ok"))
        tot += len(flags)
        bad = sum(f in (False, "False") for f in flags)
        rej += bad
        if not bad:
            continue
        name = r["name"]
        if name in TEXTBOOK:
            cause = ("Generator fails the symmetry condition",
                     "SymPy's heuristic returns a generator that fails the textbook condition "
                     "eta_x + (eta_y - xi_x) F - xi_y F**2 - xi F_x - eta F_y = 0 for y' = F, "
                     "checked independently of delierium.", "")
        elif name in NAN:
            cause = ("nan as generator", "SymPy's heuristic returns (nan, nan).", "")
        elif name == "1.202":
            cause = ("Generator fails the symmetry condition", "",
                     "SymPy's generator has g(y), h(y) where the equation has g(x), h(x) (its "
                     "integral in y of an expression in x).")
        else:
            cause = branch("SymPy", "sympy/sympy#30643")
            cause = (cause[0], cause[1] + "\n\n[^zoo]: SymPy's ComplexInfinity: a "
                     "division by zero inside its heuristics.", cause[2])
        paras.append(kamke_paragraph(name, K[name][0], "SymPy", gens.get(name, []), flags, cause))
    text = ["## SymPy\n",
            "SymPy 1.14.0 (`infinitesimals`, `checkinfsol`): some generators of first order "
            "ODEs by heuristics; everything else raises NotImplementedError "
            "(`benchmarks/sympy_symmetries.py`, 60 s per task).\n",
            f"Catalogue ({len(CATALOG)} entries), `infinitesimals(hint=\"all\")`:\n",
            "| result | entries |", "|---|---|",
            *[f"| {k} | {v} |" for k, v in c.most_common()], "",
            f"Kamke chapters 1 and 2: SymPy's generators of the first order ODEs (every "
            f"heuristic separately), checked by "
            f"{DELI}: {tot} generators, {rej} rejected. Every rejection was checked "
            f"independently of delierium (the textbook condition for y' = F, or the branches); "
            f"delierium was right in all of them.\n",
            f"### Entries that differ ({len(paras)})\n", *grouped(paras, header=["entry", "equation", "generators", "rejected", "note"])]
    return "\n".join(text)


def extras_kamke():
    K = kamke()
    gens = old_generators(HERE / "extras-kamke.jsonl", "extras")
    cross = [r for r in load("extras-kamke.jsonl") if r.get("tool") == "cross_extras"]
    paras, tot, rej = [], 0, 0
    for r in sorted(cross, key=lambda r: [int(t) for t in r["name"].split(".")]):
        if r.get("status") != "ok":
            continue
        flags = listed(r.get("ok"))
        tot += len(flags)
        bad = sum(f in (False, "False") for f in flags)
        rej += bad
        if bad:
            paras.append(kamke_paragraph(
                r["name"], K[r["name"]][0], "sympy-extras", gens.get(r["name"], []), flags,
                branch("sympy-extras", "Upabjojr/sympy-extras#72")))
    return tot, rej, paras


def section_blad():
    rows = load("blad.jsonl")
    c = collections.Counter(
        "agree" if r.get("check") == "agree" else
        "differ" if r.get("status") == "ok" else
        "not supported (" + r["check"].split()[0] + ")" if r.get("status") == "unsupported" else
        r.get("status") for r in rows
    )
    differ = [r for r in rows if r.get("status") == "ok" and r.get("check") != "agree"]
    text = ["## BLAD (DifferentialAlgebra)\n",
            "Boulier's BLAD through DifferentialAlgebra: the Rosenfeld-Groebner decomposition of "
            "delierium's determining equations with an orderly ranking; the dimension is the "
            "number of parametric derivatives (`benchmarks/blad_crosscheck.py`, 300 s). BLAD "
            "takes rational coefficients only.\n",
            "| result | entries |", "|---|---|", *[f"| {k} | {v} |" for k, v in c.most_common()],
            "", f"### Entries that differ ({len(differ)})\n"]
    text += grouped([paragraph(CAT[r["name"]], str(r), ("Not traced", "", "")) for r in differ])
    return "\n".join(text)


def tool_counts():
    """(tool, what it computes, compared, same, differ) for the summary."""
    out = []
    cat = load("sympy-catalog.jsonl")
    x = {r["name"]: r for r in cat if r.get("tool") == "extras"}
    finite = [e for e in CATALOG if isinstance(e.dimension, int)]
    ok = [e for e in finite if x.get(e.name, {}).get("status") == "ok"]
    detail = by_name(load("extras-detail.jsonl"))
    wrong = sum(1 for d in detail.values() if "error" not in d and (d["wrong"] or d["n"] > CAT[d["name"]].dimension))
    out.append((EXTRAS, "generators, polynomial ansatz of degree <= 2", len(ok),
                sum(int(x[e.name]["n"]) == e.dimension for e in ok), f"{wrong} wrong; fewer by design"))
    for tool, label, what in [
        ("reduce", "LIEPDE (REDUCE)", "generators (CRACK)"),
        ("relie", "ReLie 3.0 (REDUCE)", "generators (CRACK)"),
        ("dimsym", "DIMSYM 2.3 (REDUCE)", "generators"),
        ("spde", "SPDE 1986 (REDUCE)", "generators"),
    ]:
        rows = load(f"{tool}.jsonl")
        compared = [r for r in rows if r.get("status") in ("same dimension", "different dimension")]
        # an entry with a published generator outside the tool's span differs too
        same = sum(r["status"] == "same dimension" and not listed(r.get("wrong_generators"))
                   and not listed(r.get("catalogue_not_in_span")) for r in compared)
        out.append((label, what, len(compared), same, len(compared) - same))
    rows = [r for r in load("mathlie-compare.jsonl")
            if r.get("status") == "ok" and r.get("dimension") is not None]
    same = sum(str(r["dimension"]) == str(r["expected"]) and not listed(r.get("wrong_generators"))
               and not listed(r.get("catalogue_not_in_span")) for r in rows)
    out.append(("MathLie 3.0 (Mathematica 15.0)", "generators", len(rows), same, len(rows) - same))
    rows = load("symmgrp.jsonl")
    compared = [r for r in rows if r.get("status") in ("same dimension", "different dimension")]
    out.append(("symmgrp2020 (Maxima)", "determining equations", len(compared),
                sum(r["status"] == "same dimension" for r in compared),
                sum(r["status"] == "different dimension" for r in compared)))
    rows = load("blad.jsonl")
    compared = [r for r in rows if r.get("status") == "ok"]
    out.append(("BLAD (DifferentialAlgebra)", "Rosenfeld-Groebner, dimension", len(compared),
                sum(r.get("check") == "agree" for r in compared),
                sum(r.get("check") != "agree" for r in compared)))
    return out


def fmt_seconds(t):
    if t < 0.001:
        return "< 0.001"
    return f"{t:.3f}" if t < 0.1 else f"{t:.2f}" if t < 10 else f"{t:.0f}"


def quantile(ts, q):
    ts = sorted(ts)
    return ts[min(len(ts) - 1, int(q * len(ts)))]


def perf_row(label, what, tool, deli, limit):
    """A table row: tool and delierium on the entries both answered (name -> seconds;
    None: the tool failed - timeout or out of memory; in deli, None: answered, not timed)."""
    both = [n for n, t in tool.items() if t is not None and deli.get(n) is not None]
    failed = sum(t is None and n in deli for n, t in tool.items())
    a, b = [tool[n] for n in both], [deli[n] for n in both]
    if not both:
        return f"| {label} | {what} | 0 | | | | | | | |"
    faster = sum(x < y for x, y in zip(a, b))
    return (f"| {label} | {what} | {len(both)} | {fmt_seconds(statistics.median(a))} | "
            f"{fmt_seconds(quantile(a, 0.9))} | {fmt_seconds(sum(a))} | "
            f"{fmt_seconds(statistics.median(b))} | {fmt_seconds(quantile(b, 0.9))} | "
            f"{fmt_seconds(sum(b))} | {faster} | {failed} ({limit}) |")


def section_performance():
    catalog = collections.defaultdict(dict)
    for r in load("sympy-catalog.jsonl"):
        if r.get("tool"):
            catalog[r["tool"]][r["name"]] = r
    janet = {n: r["time"] for n, r in catalog["deli_janet"].items() if r["status"] == "ok"}
    solver = {r["name"]: r["t"] for r in load("solver.jsonl") if "error" not in r}
    failed = ("timeout", "out of memory", "memory")

    def times(rows, key, ok, timeout=lambda r: r.get("status") in failed):
        out = {}
        for r in rows:
            if ok(r):
                out[r["name"]] = key(r)
            elif timeout(r):
                out[r["name"]] = None
        return out

    gens = [
        perf_row("sympy-extras fbca643a", "generators (ansatz)",
                 times(catalog["extras"].values(), lambda r: r["time"],
                       lambda r: r["status"] == "ok"), solver, "60 s"),
    ]
    for tool in ("reduce", "relie", "dimsym", "spde"):
        gens.append(perf_row(
            dict(reduce="LIEPDE", relie="ReLie 3.0", dimsym="DIMSYM 2.3", spde="SPDE 1986")[tool],
            "generators", times(load(f"{tool}-raw.jsonl"), lambda r: r["time"],
                                lambda r: "status" not in r), solver, "120 s"))
    gens.append(perf_row("MathLie 3.0", "generators",
                         times(load("mathlie.jsonl"), lambda r: r["ms"] / 1000,
                               lambda r: r["status"] == "ok"), solver, "120 s, 8 GB"))
    symmgrp = load("symmgrp.jsonl")
    blad = load("blad.jsonl")
    deteq = {r["name"]: r["deteq_time"] for r in blad if r.get("deteq_time") is not None}
    dims = [
        perf_row("symmgrp2020 (Maxima)", "determining equations",
                 times(symmgrp, lambda r: r["symmgrp_time"], lambda r: "symmgrp_time" in r,
                       lambda r: r["status"] == "symmgrp timeout"), deteq, "120 s"),
        perf_row("BLAD (DifferentialAlgebra)", "dimension (Rosenfeld-Groebner)",
                 times(blad, lambda r: r["deteq_time"] + r["blad_time"],
                       lambda r: r["status"] == "ok",
                       lambda r: "out of" in str(r.get("status"))), janet, "300 s"),
    ]
    weyl = load("weyl.jsonl")
    plural = perf_row("Singular Plural", "Groebner basis in the Weyl algebra",
                      times(weyl, lambda r: r["plural_time"], lambda r: r["status"] == "agree",
                            lambda r: r["status"] == "Plural timeout"),
                      {r["name"]: r["delierium_time"] for r in weyl if "delierium_time" in r}
                      | {r["name"]: None for r in weyl if r["status"] == "Plural timeout"},
                      "60 s")
    cocoa = load("cocoa.jsonl")
    deli_cocoa = {r["name"]: r["delierium"]["time"] for r in cocoa
                  if r["delierium"].get("status") == "ok"}
    janet_rows = [
        perf_row("CoCoA 5.4 (CPU time)", "Janet basis of a polynomial ideal",
                 {r["name"]: r["cocoa"]["time"] for r in cocoa if "cocoa" in r}, deli_cocoa, "–"),
        perf_row("Singular 4 `rJanet`", "Janet basis of a polynomial ideal",
                 {r["name"]: r["singular"]["time"] for r in cocoa if "singular" in r},
                 deli_cocoa, "–"),
        plural,
    ]
    gap_rows = load("gap.jsonl")
    if any("gap_time" in r for r in gap_rows):
        janet_rows.append(perf_row(
            "GAP 4 (CPU time)", "Lie algebra invariants (GAP: and Levi decomposition)",
            {r["name"]: r["gap_time"] for r in gap_rows if "gap_time" in r},
            {r["name"]: r["delierium_time"] for r in gap_rows if "delierium_time" in r}, "–"))
    sympy_ok = [r["time"] for r in catalog["sympy_all"].values() if r["status"] == "ok"]
    integ = [r["time"] for r in load("integrate.jsonl") if r["status"] == "ok"]
    gap = [r["delierium_time"] for r in load("gap.jsonl") if r.get("status") == "agree"]
    head = ["| tool | computes | entries | median s | 90 % s | total s | delierium median s | "
            "90 % s | total s | tool faster | tool failed (limit) |",
            "|---|---|---|---|---|---|---|---|---|---|---|"]
    return "\n".join([
        "## Performance\n",
        "Wall-clock seconds per entry, on the entries both the tool and delierium answered, "
        "from the same runs as above (3 processes at a time, nice 19, so the times are those "
        "of a loaded machine). REDUCE packages: the REDUCE process including its start "
        "(about 0.05 s); MathLie: inside the Mathematica kernel; delierium and the Python "
        "tools: inside the worker process, without Python's start and imports; CoCoA, Singular "
        "and GAP: the time of the computation inside one session for all systems. The times count "
        "every answer, right or not. *tool failed*: entries delierium answered and the tool "
        "did not within its limits.\n",
        "Generators: delierium's `lie_symmetries(...).generators()` (finite entries, 300 s "
        "limit; the tools did all entries, so only the finite ones count here).\n",
        *head, *gens, "",
        "Determining equations and dimension: delierium's determining equations "
        "(`overdetermined_system_pde`) for symmgrp; delierium's determining equations and "
        "Janet basis (the dimension) for BLAD, whose time includes delierium's determining "
        "equations, its input.\n",
        *head, *dims, "",
        "Janet bases and Lie algebras:\n",
        *head, *janet_rows, "",
        f"- SymPy 1.14 (`infinitesimals(hint=\"all\")`, 60 s): {len(sympy_ok)} entries "
        f"answered, median {fmt_seconds(statistics.median(sympy_ok))} s; for the others it "
        f"raises at once (NotImplementedError and errors) or times out "
        f"({sum(r['status'] == 'timeout' for r in catalog['sympy_all'].values())}).",
        *([] if any("gap_time" in r for r in gap_rows) else [
            f"- GAP 4: its time is not recorded (from the next run on); delierium's invariants "
            f"of the {len(gap)} algebras: median {fmt_seconds(statistics.median(gap))} s, "
            f"total {fmt_seconds(sum(gap))} s."]),
        f"- delierium's `integrate_ode` (300 s): the {len(integ)} solved ODEs median "
        f"{fmt_seconds(statistics.median(integ))} s, 90 % {fmt_seconds(quantile(integ, 0.9))} s.",
        "",
    ])


HEADER = """# delierium compared with other tools

How {deli} compares with other programs for Lie point symmetries, Janet bases and
Lie algebras, on the {entries} equations of its catalogue (`tests/symmetry_catalog.py`: {odes} ODEs,
{systems} ODE systems, {pdes} PDEs from textbooks, handbooks, EqWorld and machine-learning
benchmarks, each with the dimension of its symmetry algebra and the published generators,
{gens} in all; {finite} entries have a finite algebra).

Every difference between a tool and delierium was checked against delierium's determining
equations: a generator is a symmetry if and only if it satisfies them, and the dimension is
that of the Janet basis. Where a tool and delierium disagreed, delierium was right. For
each catalogue entry where a tool differs there is a row in the tool's file in `benchmarks/differences/`: the
equation, the dimension, what the tool returned, the generators it got wrong or missed, and
the cause. The dimension given is the catalogue's, the same as delierium's; *rejected*
generators fail delierium's determining equations (no symmetries); *missing* are published
generators outside the span of the tool's generators; *not closed*: the tool's generators are
not closed under commutators. The sources of the equations are in `tests/symmetry_catalog.py`;
the Kamke equations of chapters 1 and 2 are those of SymPy's test suite.

**Setup.** AMD Ryzen 9 7900X (12 cores, 24 threads), 29 GB, Linux 7.0; Python 3.14.4,
SymPy 1.14.0, python-flint 0.9.0. The full run of 2026-11-28 (delierium 2.7.2 + #121; 2.7.3
and 2.7.4 for the entries added on 2026-11-29) was updated on 2026-12-06 with {deli}
(symengine 0.15.0; refresh-181.sh, HARDWARE-refresh-2026-12-06.md): every tool on the 316
entries added since (only-181.txt), and delierium's own runs (Janet bases and timings, BLAD,
CoCoA, Weyl algebras, solver, integrate_ode) on the whole catalogue; the other tools' results
for the earlier entries are those of 2026-11-28/29. Every entry in its own process with a
time limit (60 to 300 s, given per tool) and a memory limit, nice 19, at most 3 processes at
a time (5 for the later stages of 2026-12-06). The scripts are in `benchmarks/`, the raw
results in `benchmarks/tool-comparison/`; tools that may not be redistributed (MathLie,
ReLie, DIMSYM) are not included, nor their output.

"Not compared" covers what a tool cannot take (first order ODEs for MathLie, equations not
solved for a derivative, arbitrary functions of expressions for some), its timeouts, and
comparisons over the limits; such entries are counted in each tool's table but get no
paragraph.
"""


JANET = """## Janet bases, Groebner bases, Lie algebras

- **CoCoA 5.4 and Singular 4** (`benchmarks/cocoa_janet.py`): linear systems with constant
  coefficients are polynomial ideals, and the minimal reduced Janet basis of an ideal is
  unique for a term order. {cocoa} systems (7 from the literature, 200 random): delierium's
  Janet basis, CoCoA's `JanetBasis` (JBMill) and Singular's `rJanet` are the same for
  {cocoa_same}.
- **Singular Plural** (`benchmarks/weyl_janet.py`): systems with polynomial coefficients as
  left ideals of the Weyl algebra (the Leibniz rule); each basis reduces the other to zero,
  and the leading derivatives agree. {weyl} systems: {weyl_agree} agree, {weyl_differ} differ, {weyl_timeout} Plural timeouts
  (60 s).
- **GAP 4** (`benchmarks/gap_lie_algebra.py`): for the {gap} complete generator lists of finite
  algebras in the catalogue, delierium's structure constants as
  `LieAlgebraByStructureConstants`: derived and lower central series, solvability,
  nilpotency, center and Killing form agree for all {gap_agree} that GAP can take ({gap_skip} skipped: the
  constants are not rational at the parameter values).
"""


TODAY = """## delierium alone

- Dimension: right for all {entries} entries (`pytest -m slow`); all {gens} published generators
  confirmed by its determining equations.
- Generators by its solver (`lie_symmetries(...).generators()`): complete for {solver_complete} of the {finite}
  finite entries; every generator it returns is verified ({solver_errors} errors).
- `integrate_ode` with the catalogue's generators: {integrate_ok} of the {integrate} ODEs solved
  ({integrate_unsolved} unsolved, {integrate_timeout} timeouts at 300 s, {integrate_error} errors).
- `integrate_ode` on Polyanin-Zaitsev's handbook (#216): {pz_verified} of {pz} ODEs solved and
  verified ({pz_unverified} solutions not verified, {pz_unsolved} unsolved, {pz_timeout} timeouts
  at 20-60 s, {pz_error} errors, {pz_crash} crashes); the gaps by section in
  [benchmarks/differences/polyanin-zaitsev.md](benchmarks/differences/polyanin-zaitsev.md).
- Not supported: systems of PDEs (#21); Painleve VI and EqWorld ODE 3.11 (the Janet basis
  exceeds 6 GB).
"""


ERRATA = """## Errors in the sources

Misprints and wrong statements found while building the catalogue, each checked against
delierium's determining equations; details in the `note` of the entry in
`tests/symmetry_catalog.py`.

Books:

- Ibragimov (ed.), CRC Handbook, Vol. 1 (1994):
  - 10.5, p. 134: `q = ±u**u` for `±u**n`.
  - 10.8, p. 156, anisotropic diffusion: a1 x d/dx + a2 y d/dy - 2 d/du, the sign of 2 d/du is wrong.
  - 10.10, p. 164, both potential hyperbolic heat equations: U4 has 2l - n (2l - m) for l + n (l + m) and is no symmetry.
  - 10.11, p. 169: ν X d/dx for ν x d/dx.
  - 11.8, p. 193: u-component of X4 -μ (x + γ t) u/(3 β) for +μ (x - γ t) u/(3 β).
  - 11.10, p. 196: X3 = t d/dt + 3x d/dx + 2u d/du is no symmetry; it is x d/dx + u d/du.
  - 12.4.1, p. 209: X5 = x d/dx - u d/du for x d/dx - u/2 d/du.
  - 12.4.2, p. 216: d/dx for x d/dx in Y5; 12.4.3, p. 215: d/dt for t d/dt in X6.
- Ibragimov (ed.), CRC Handbook, Vol. 2 (1995), 17.11.2, p. 448: X6 of the 3D
  Khokhlov-Zabolotskaya equation is the 2D one and no symmetry.
- Schwarz, Algorithmic Lie Theory (2008), Appendix E:
  - Kamke 3.45: class `S^3_7` in the table (p. 412), `S^3_{4,5}` in the listing (p. 414); 4 is right.
  - Kamke 6.126: class 8 in the table, two generators in the listing; 2 is right.
  - Kamke 6.219, p. 410: square lost in the equation (`c**2`), the generator off by a factor a.
  - Kamke 6.243, p. 411: class `S^2_{2,1}` holds only for b = 0.
  - Kamke 6.244, p. 411: class `S^2_{3,2}`, but the algebra is solvable (l3,2, c = -1): `S^2_{3,3}`.
  - Kamke 7.12, p. 412: class `S^3_{4,4}`, but his generators span sim(2), l4,10 over C: `S^3_{4,1}`.
  - Theorems 5.9 and 5.14: group g27 for g25 in `S^2_{2,2}` and `S^3_{2,2}`; Corollary 5.3:
    the nonsolvable four-dimensional algebra is that of `S^3_{4,2}`, not `S^3_{4,1}`.
  - Theorem 6.13: in (6.31) the coefficients of σ<sub>y</sub> and ρ<sub>y</sub> need the opposite sign
    (Example 6.13 with x and y exchanged); (6.30) has an undefined f.
  - Theorem 6.31 a), (6.74): in the third equation the coefficient of ρ<sub>x</sub> needs the opposite
    sign (σ = x, Kamke 3.7 and 3.33; (6.75) for A and B is right).
  - Theorem 6.33 b), (6.91): ρ<sub>1</sub> = exp ∮ J1 dx + (J2 + σ<sub>yy</sub>/σ<sub>y</sub>) dy, printed with J2 dx
    (Example 6.39 has J1); Example 6.39: J4 = 6x/(y³(x - 1)) = -B1, printed with a minus sign.
  - Theorem 6.13 b), (6.32): the second equation for ρ lacks the + before (a2 c<sub>1</sub>/2 - a3)ρ<sub>x</sub>.
  - Theorems 6.10 b), 6.11 b), 6.12 b), 6.13 b): for a J3,7 Janet basis the coefficients of
    the equation for ξ<sub>x</sub> are named a2 (of η) and a3 (of ξ), there is no a1; Appendix B
    does not say so.
  - Theorem 6.10 b), (6.20): R<sub>y</sub> = (-R² + αR + B)/c - c<sub>x</sub>R/c² with α = a2 c + a3,
    printed with the opposite signs; B<sub>y</sub> = 2 a2 B, printed 2 (c<sub>x</sub> + a3 c)/c² B; B is
    rational: 4c²B = a2 c³c<sub>y</sub> + a3 c c<sub>x</sub> + c⁴a2<sub>y</sub> - c³a2<sub>x</sub> + c³a3<sub>y</sub> - c²a3<sub>x</sub> + c c<sub>xx</sub> - 2c<sub>x</sub>²
    (from the integrability of the system for R); counterexample: CRC Vol. 3, 8.2.2, L3;8 III,
    σ = x + y, ρ = y - x.
  - Example 6.22: the canonical form v''' v⁵ + 3 v'' v' v⁴ + 2 v'' v² + 1 = 0 has only d/du; with
    2 v'' v³ it has the algebra of `S^3_{3,2}`.
- Zwillinger, Handbook of Differential Equations (3rd ed.), Table 82.5: for y'' = C exp(y') the generator
  x d/dx + (x + y) d/dy is no symmetry; x d/dx + (y - x) d/dy.
- Steeb, Continuous Symmetries ... (2nd ed., 2007), Section 13.2, stochastic Fokker-Planck equation: the generators of
  cases 3 and 4 fit C = g²/2, not the printed C = g/2; case 3: Z4 = e^t d/dx (printed e^t d/dt); case 4:
  Z5 = t x d/dx - (ln x + t/2) u d/du (printed without the factor t).
- Stephani (1989), Exercise 8.4.4, p. 79: X1 = y d/dx - x d/dy is no symmetry of y'' = 2(xy' - y)/x²;
  y d/dx + (x + 2y²/x) d/dy.
- Bluman, Anco (2002), (3.264): four symmetries with d/dy; d/dy is none, three as at (3.194).
- Arrigo (2015), (2.155b): `+(x**2 + y**2)**2*T_y` for minus.

SymPy's Kamke test suite (against Schwarz): 6.12 has an extra -y, 6.162 `y**2` for `y**3`,
7.10 `-3*y'**2` for `-3*y''**2`; 6.171 has d x where Schwarz prints d (both without symmetries).

Articles:

- Gabel, Quax, Gavves (2024), table A1: equations 13, 20 and 21, the printed generators do not
  solve the determining equations.
- Ko, Kim, Lee, arXiv:2410.21853v2, appendix D.3: the nKdV generator e<sup>t/t0</sup> d/dt for e<sup>-t/t0</sup> d/dt.
- Basarab-Horwath, Gungor, Lahno, arXiv:0802.0367: σ misprinted on p. 48; 5.3-6, G garbled;
  5.3-7 labelled ⟨t d<sub>t</sub>, t u d<sub>u</sub>⟩, but t u d<sub>u</sub> is no symmetry.
- Hussain et al., Symmetry 17 (2025) 1717, (14): V1 and V6 do not solve the determining equations.
- Halder, Paliathanasis, Seshadri, Leach, arXiv:2006.00846, Section 3: Γ<sub>5a</sub> needs the sign of
  its d/du part changed; a scaling and two families are missing.
- Samina et al., Symmetry 17 (2025) 355, subcase 2.1.1: dimension 8, not 9 (Y6 - Y9 is in the principal algebra).
- Marquez, Bruzon, Symmetry 11 (2019) 840, case 6: `-(1 + e**(-f0))` for `-(1 - e**(-f0))`.
- Plaatjie, Symmetry 18 (2026) 1598, (6): seven generators, the algebra is infinite.
- Huang, Ivanova, math-ph/0702072, Table 4, case 7f: with f = e<sup>-2x+γe<sup>-x</sup></sup> the
  generators need -γ for γ.
- Huang, Zhou, arXiv:1101.4755: Table 1, case 3, t d/dt + x d/dx for x d/dx; Table 3, case 2*, -qν for
  -pν; case 5, t d/dt for (2p + q) t d/dt.
- Levi, Sekera, Winternitz, arXiv:1712.09811, (15): Ŷ2 = x d/dy for x d/dx (= d/dt in (17)).
- Levi, Sekera, Winternitz, arXiv:1712.09811, section 3: (30), k2 = k3 = 0, only d/dx (y d/dy - x d/dx
  does not leave k1 y'/y² invariant); (32), d/dx and y d/dy for k1 = 0, not k1 = 1; (34) is printed with
  3 y'y''/y for 3 y'y'''/y, and with it x d/dx - 4 y d/dy needs β = 0, the δ case has only d/dx; (35),
  α = β = δ = 0: x d/dx + 4 y d/dy for x d/dx + y d/dy; (36), α = γ = 0: x d/dx - y d/dy needs β = 0.
- Gervang, Luesink, arXiv:2408.07426, Table 6: the Hunter-Saxton algebra is infinite
  (F(t) d/dx + F'(t) d/du for every F), not four-dimensional; dispersive Hunter-Saxton: v1 has
  (u + 1) d/du for (u - 1) d/du.
- Abuloha, Aloqeili, Al-Dweik, Mahomed, arXiv:2602.13317: L4;6 (Tables 1 and 2), X4 = x d/dx + (2u + x²/2) d/du,
  printed with u d/dx; L6;2 (Table 2), X5 = (x² - u²) d/dx + 2xu d/du, printed with d/du twice.
- Ibragimov, Meleshko, Archives of ALGA vol. 4, p. 96, (4.97): y'' - 3y'²/y + y²(y² + 1) = 0 is called linearizable
  by a point transformation; Lie's test fails and the symmetry algebra has dimension 1 (y(y² + 1) would give 8).
"""


REPRO = """## Reproduction

    benchmarks/tool-comparison/refresh.sh      # everything below, about 8.7 hours at 3 processes
    benchmarks/tool-comparison/refresh-181.sh  # new entries (only-181.txt) and delierium's runs, about 4 hours
    benchmarks/tool-comparison/pipeline.sh     # all tools
    benchmarks/tool-comparison/rerun.sh        # the stages repeated after the fix
    benchmarks/tool-comparison/extras-update.sh  # sympy-extras fbca643a
    benchmarks/tool-comparison/add-entries.sh NAMES  # only new entries, merged by name
    uv run python benchmarks/tool-comparison/report.py > BENCHMARK.md

The tools need local installations: REDUCE (with LIEPDE and SPDE; ReLie and DIMSYM from
their authors), Mathematica with MathLie, Maxima with symmgrp2020, CoCoA 5, Singular, GAP;
SymPy and DifferentialAlgebra come from PyPI, sympy-extras from its git repository
(`uv run --with ...`).
"""


def counts():
    """The numbers of the header, the Janet section and delierium's own results."""
    kinds = collections.Counter(e.kind for e in CATALOG)
    solver = load("solver.jsonl")
    integrate = collections.Counter(r["status"] for r in load("integrate.jsonl"))
    weyl = load("weyl.jsonl")
    gap = load("gap.jsonl")
    return {
        "deli": DELI, "entries": len(CATALOG), "odes": kinds["ode"], "systems": kinds["odes"],
        "pdes": kinds["pde"], "gens": sum(len(e.generators) for e in CATALOG),
        "finite": len(solver),
        "solver_complete": sum(r.get("verified") is True and r["n"] == r["expected"] for r in solver),
        "solver_errors": sum("error" in r for r in solver),
        "integrate": sum(integrate.values()), "integrate_ok": integrate["ok"],
        "integrate_unsolved": integrate["unsolved"], "integrate_timeout": integrate["timeout"],
        "integrate_error": integrate["error"],
        "cocoa": len(load("cocoa.jsonl")),
        "cocoa_same": sum(r["verdict"] == "same Janet basis" for r in load("cocoa.jsonl")),
        "weyl": len(weyl), "weyl_agree": sum(r["status"] == "agree" for r in weyl),
        "weyl_timeout": sum(r["status"] == "Plural timeout" for r in weyl),
        "weyl_differ": sum(r["status"] not in ("agree", "Plural timeout") for r in weyl),
        "gap": len(gap), "gap_agree": sum(r.get("status") == "agree" for r in gap),
        "gap_skip": sum(r.get("status") != "agree" for r in gap),
        **polyanin_zaitsev_counts(),
    }


PZ_STATUSES = ("verified", "unverified", "unsolved", "timeout", "error", "crash", "memory")


def polyanin_zaitsev_counts():
    """integrate_ode on the handbook of Polyanin and Zaitsev (#216)."""
    c = collections.Counter(r["status"] for r in load("polyanin-zaitsev.jsonl"))
    return {"pz": sum(c.values()), **{f"pz_{s}": c[s] for s in PZ_STATUSES}}


def polyanin_zaitsev_gaps():
    """benchmarks/differences/polyanin-zaitsev.md: per section of the handbook, how many
    ODEs integrate_ode solves; the numbers of the others, by status."""
    rows = load("polyanin-zaitsev.jsonl")
    sections = {}
    for r in rows:
        sections.setdefault(".".join(r["number"].split(".")[:2]), []).append(r)
    lines = [
        "# Polyanin-Zaitsev: gaps of `integrate_ode`",
        "",
        "`integrate_ode` on the ODEs of A. D. Polyanin, V. F. Zaitsev, *Handbook of Ordinary",
        "Differential Equations*, 3rd ed. (#216), those of numeric order; a solution counts as",
        "verified when the residual of the ODE vanishes. Equations by their number in the book.",
        "Run conditions: `benchmarks/tool-comparison/HARDWARE-polyanin-zaitsev-2026-12-07.md`.",
        "",
        "| Section | ODEs | " + " | ".join(PZ_STATUSES) + " |",
        "|---|" + "---:|" * (len(PZ_STATUSES) + 1),
    ]
    for name, rs in sections.items():
        c = collections.Counter(r["status"] for r in rs)
        lines.append(f"| {name} | {len(rs)} | " + " | ".join(str(c[s]) for s in PZ_STATUSES) + " |")
    lines.append("")
    for name, rs in sections.items():
        gaps = [r for r in rs if r["status"] != "verified"]
        if not gaps:
            continue
        lines += ["<details>", f"<summary>{name}: {len(gaps)} not solved</summary>", ""]
        for status in PZ_STATUSES[1:]:
            numbers = [r["number"] for r in gaps if r["status"] == status]
            if numbers:
                lines += [f"- {status}: " + ", ".join(numbers), ""]
        lines += ["</details>", ""]
    return "\n".join(lines)


def summary():
    lines = ["| tool | computes | entries compared | same as delierium | differ |",
             "|---|---|---|---|---|",
             "| SymPy 1.14 | some generators of first order ODEs | first order ODEs only | see below | see below |"]
    for label, what, n, same, differ in tool_counts():
        lines.append(f"| {label} | {what} | {n} | {same} | {differ} |")
    c = counts()
    lines += [f"| CoCoA 5.4, Singular 4 | Janet bases of polynomial ideals | {c['cocoa']} systems | {c['cocoa_same']} | {c['cocoa'] - c['cocoa_same']} |",
              f"| Singular Plural | Groebner bases in the Weyl algebra | {c['weyl_agree'] + c['weyl_differ']} systems | {c['weyl_agree']} | {c['weyl_differ']} |",
              f"| GAP 4 | Lie algebra invariants | {c['gap_agree']} algebras | {c['gap_agree']} | 0 |"]
    return "## Summary\n\n" + "\n".join(lines) + "\n"


def superscripts(text):
    """Every power x^e as x<sup>e</sup> (GitHub renders it as a real power): e is a
    parenthesized group (its parentheses dropped) or a number or name (1.5, n, sigma);
    powers in exponents too. Also <= and >= as signs."""
    out, i = [], 0
    while i < len(text):
        c = text[i]
        if c != "^":
            out.append(c)
            i += 1
            continue
        i += 1
        if i < len(text) and text[i] == "(":
            depth, j = 0, i
            while j < len(text):
                depth += {"(": 1, ")": -1}.get(text[j], 0)
                if depth == 0:
                    break
                j += 1
            exponent, i = text[i + 1 : j], j + 1
        else:
            m = re.match(r"-?[\w.]+", text[i:])
            exponent = m.group(0) if m else ""
            i += len(exponent)
        out.append(f"<sup>{superscripts(exponent)}</sup>")
    return "".join(out).replace(" <= ", " ≤ ").replace(" >= ", " ≥ ")


GREEK = {
    "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "epsilon": "ε", "eps": "ε", "zeta": "ζ",
    "eta": "η", "theta": "θ", "kappa": "κ", "lambda": "λ", "mu": "μ", "nu": "ν", "xi": "ξ",
    "pi": "π", "rho": "ρ", "sigma": "σ", "tau": "τ", "phi": "φ", "chi": "χ", "psi": "ψ",
    "omega": "ω", "Gamma": "Γ", "Delta": "Δ", "Lambda": "Λ", "Phi": "Φ", "Psi": "Ψ",
    "Omega": "Ω",
}


def markup(text):
    """Outside code spans: Greek names as letters (eta -> η), subscripts u_xx as
    u<sub>xx</sub>, powers as <sup>."""
    parts = text.split("`")
    for k in range(0, len(parts), 2):
        t = re.sub(r"(?<![A-Za-z])(" + "|".join(GREEK) + r")(?=\d|_|\b)",
                   lambda m: GREEK[m.group(1)], parts[k])
        t = re.sub(r"(?<![\w])([A-Za-zα-ωΑ-Ω]{1,6}\d*)_([A-Za-z0-9]{1,4})(?![\w])",
                   r"\1<sub>\2</sub>", t)
        # the outer derivative of divergence form, (u u_x)_x
        t = re.sub(r"([)\]])_([A-Za-z0-9]{1,4})(?![\w])", r"\1<sub>\2</sub>", t)
        t = re.sub(r"λ_(?![\w])", "λ", t)  # the parameter lambda_ (lambda is a keyword)
        t = re.sub(r"(?<![\w])(f0|e1|e2|e3|c1|c2)(?![\w])", lambda m: f"{m[1][0]}<sub>{m[1][1]}</sub>", t)
        t = re.sub(r"(?<![\w])exp\(", "e^(", t)
        t = re.sub(r"(?<![\w])sqrt\(([\w.]+)\)", r"√\1", t)
        t = re.sub(r"(?<![\w])sqrt\(", "√(", t)
        t = superscripts(t.replace("[^", "\x01")).replace("\x01", "[^")  # footnotes
        parts[k] = re.sub(r"(?<![\w^])zoo(?![\w\]])", "zoo[^zoo]", t)
    return "`".join(parts)


def main():
    parts = {}
    parts["sympy"] = section_sympy()
    parts["extras"] = section_extras()
    parts["reduce"] = section_reduce(
        "reduce", "LIEPDE (REDUCE)",
        "Thomas Wolf's LIEPDE, the determining equations solved by CRACK (REDUCE CSL rev. 7335, "
        "120 s; `benchmarks/reduce_symmetries.py`). The comparison checks the dimension, each "
        "generator against delierium's determining equations, the closure, and the published "
        "generators in the tool's span.")
    parts["relie"] = section_reduce(
        "relie", "ReLie (REDUCE)",
        "Francesco Oliveri's ReLie 3.0, also with CRACK (`benchmarks/relie_symmetries.py`; ReLie "
        "is not redistributed); compared as LIEPDE.")
    parts["dimsym"] = section_reduce(
        "dimsym", "DIMSYM (REDUCE)",
        "DIMSYM 2.3 (Sherring, Prince, Jerie), with its own solver (`benchmarks/dimsym_symmetries.py`; "
        "DIMSYM is not redistributed); compared as LIEPDE.")
    parts["spde"] = section_reduce(
        "spde", "SPDE (REDUCE)",
        "Fritz Schwarz's SPDE (1986), part of REDUCE (`benchmarks/spde_symmetries.py`); compared "
        "as LIEPDE.")
    parts["mathlie"] = section_mathlie()
    parts["symmgrp"] = section_symmgrp()
    parts["blad"] = section_blad()
    # a page break before each tool when printed (GitHub drops the style), a rule on screen
    page = '---\n\n<div style="page-break-before: always"></div>\n\n'
    tools = [page + part for part in parts.values()]
    c = counts()
    text = markup("\n\n".join([HEADER.format(**c), summary(), section_performance(), *tools, page + JANET.format(**c),
                                 TODAY.format(**c), ERRATA, REPRO]))
    text, files = beautify.beautify(text)  # links, contents, the differences in their files
    print(text, end="")
    files[str(beautify.DIFFERENCES / "polyanin-zaitsev.md")] = polyanin_zaitsev_gaps()
    beautify.write_files(files)


if __name__ == "__main__":
    main()
