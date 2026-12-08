"""Layout of BENCHMARK.md, applied to the text report.py writes (or to BENCHMARK.md as it is):

- the entries where a tool differs from delierium go to one file per tool
  (benchmarks/differences/), the long lists folded; BENCHMARK.md lists the causes;
- equations in tables as math ($...$, rendered by GitHub);
- numbers right-aligned; tool and delierium side by side in the performance tables,
  with a chart of the median times;
- links from the summary to the sections, a table of contents, links back to it.

    uv run python benchmarks/tool-comparison/beautify.py BENCHMARK.md

rewrites BENCHMARK.md and the files in benchmarks/differences/ in place.
"""

import collections
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DIFFERENCES = Path("benchmarks/differences")  # relative to ROOT, as linked from BENCHMARK.md
CHART = Path("benchmarks/tool-comparison/median-times.png")
FOLD = 15  # lists longer than this are folded

# the section of each tool of the summary table, by the first word of its row
SUMMARY_SECTIONS = {
    "SymPy": "SymPy",
    "sympy-extras": "sympy-extras",
    "LIEPDE": "LIEPDE (REDUCE)",
    "ReLie": "ReLie (REDUCE)",
    "DIMSYM": "DIMSYM (REDUCE)",
    "SPDE": "SPDE (REDUCE)",
    "MathLie": "MathLie (Mathematica)",
    "symmgrp2020": "symmgrp2020 (Maxima)",
    "BLAD": "BLAD (DifferentialAlgebra)",
    "CoCoA": "Janet bases, Groebner bases, Lie algebras",
    "Singular": "Janet bases, Groebner bases, Lie algebras",
    "GAP": "Janet bases, Groebner bases, Lie algebras",
}


def slug(title):
    """GitHub's anchor of a heading: lower case, punctuation dropped, spaces as hyphens."""
    title = re.sub(r"<[^>]+>|\$", "", title).lower()
    return re.sub(r"[^\w\- ]", "", title).replace(" ", "-")


def github_anchors(text):
    """(level, title, anchor) of every heading; -1, -2, ... for repeats, as GitHub."""
    seen = collections.Counter()
    out = []
    fence = False
    for line in text.splitlines():
        if line.startswith("```"):
            fence = not fence
        m = None if fence else re.match(r"(#{1,6}) (.*)", line)
        if not m:
            continue
        title = m.group(2).strip()
        s = slug(title)
        out.append((len(m.group(1)), title, f"{s}-{seen[s]}" if seen[s] else s))
        seen[s] += 1
    return out


# ---------------------------------------------------------------- tables


def escape_pipes(line):
    """A pipe inside parentheses (Piecewise's (n > 0) | (n < 0)) as \\|, so that it does not
    end the cell."""
    out, depth, prev = [], 0, ""
    for ch in line:
        depth += (ch == "(") - (ch == ")")
        out.append("\\|" if ch == "|" and depth > 0 and prev != "\\" else ch)
        prev = ch
    return "".join(out)


def split_row(line):
    """The cells of a table row; escaped pipes stay in their cell."""
    cells = re.split(r"(?<!\\)\|", line.strip())
    return [c.strip() for c in cells[1:-1]]


def join_row(cells):
    return "| " + " | ".join(cells) + " |"


def tables(lines):
    """(start, end) of every table: header, rule, rows."""
    i = 0
    while i < len(lines) - 1:
        if lines[i].startswith("|") and re.match(r"\|[-:| ]+\|$", lines[i + 1].strip()):
            j = i + 2
            while j < len(lines) and lines[j].startswith("|"):
                j += 1
            yield i, j
            i = j
        else:
            i += 1


NUMBER = re.compile(
    r"(< ?)?[\d.,]+( s)?( of [\d.,]+)?( systems| algebras)?( \(.*\))?( ✅)?|–|"
    r"(< ?)?[\d.]+ / (< ?)?[\d.]+|\[[\d.,]+\]\(#[\w-]+\)"
)


def align_numbers(text):
    """Right-align the columns whose cells are all numbers."""
    lines = text.split("\n")
    for start, end in tables(lines):
        rows = [split_row(r) for r in lines[start + 2 : end]]
        width = len(split_row(lines[start]))
        if not rows or any(len(r) != width for r in rows):
            continue
        rule = [
            "---:" if all(NUMBER.fullmatch(r[k]) for r in rows) else "---" for k in range(width)
        ]
        lines[start + 1] = "|" + "|".join(rule) + "|"
    return "\n".join(lines)


FUNCTIONS = [
    "arcsin",
    "arccos",
    "arctan",
    "sinh",
    "cosh",
    "tanh",
    "coth",
    "sin",
    "cos",
    "tan",
    "cot",
    "exp",
    "log",
    "ln",
    "atan",
    "asin",
    "acos",
]


def to_math(cell):
    """An equation as markup (x<sup>2</sup>, u<sub>xx</sub>, √x) as LaTeX in $...$."""
    if cell in ("", "–") or "$" in cell:
        return cell
    t = cell.replace("\\|", r"\vert ")
    while re.search(r"<su[bp]>", t):
        t = re.sub(r"<sup>([^<>]*)</sup>", r"^{\1}", t)
        t = re.sub(r"<sub>([^<>]*)</sub>", r"_{\1}", t)
    t = re.sub(r"√\(([^()]*)\)", r"\\sqrt{\1}", t)
    t = re.sub(r"√(\w+)", r"\\sqrt{\1}", t)
    t = re.sub(
        r"(?<![\\\w])(" + "|".join(FUNCTIONS) + r")(?=\()",
        lambda m: {"atan": r"\arctan", "asin": r"\arcsin", "acos": r"\arccos"}.get(
            m[1], "\\" + m[1]
        ),
        t,
    )
    t = t.replace("≤", r"\le ").replace("≥", r"\ge ").replace("·", r"\cdot ")
    t = t.replace("; ", r",\quad ")
    if re.search(r"<|>(?!=)|`|\*\*", t):  # markup left over: leave it as it is
        return cell
    return f"${t.strip()}$"


def math_equations(text):
    """Equations in the column "equation" of every table as math."""
    lines = text.split("\n")
    for start, end in tables(lines):
        lines[start + 2 : end] = [escape_pipes(r) for r in lines[start + 2 : end]]
        head = split_row(lines[start])
        if "equation" not in head:
            continue
        k = head.index("equation")
        for i in range(start + 2, end):
            cells = split_row(lines[i])
            if len(cells) == len(head):
                cells[k] = to_math(cells[k])
                lines[i] = join_row(cells)
    return "\n".join(lines)


PERFORMANCE_HEAD = [
    "tool",
    "computes",
    "entries",
    "median s",
    "90 % s",
    "total s",
    "delierium median s",
    "90 % s",
    "total s",
    "tool faster",
    "tool failed (limit)",
]


def performance_tables(text):
    """Tool and delierium side by side: median, 90 % and total as "tool / delierium"."""
    lines = text.split("\n")
    rows_seen = []
    for start, end in reversed(list(tables(lines))):
        if split_row(lines[start]) != PERFORMANCE_HEAD:
            continue
        out = [
            "| tool | computes | entries | median s<br>tool / delierium "
            "| 90 % s<br>tool / delierium | total s<br>tool / delierium "
            "| tool faster | tool failed (limit) |",
            "|---|---|---|---|---|---|---|---|",
        ]
        for line in lines[start + 2 : end]:
            c = split_row(line)
            rows_seen.append(c)
            pairs = [f"{c[3]} / {c[6]}", f"{c[4]} / {c[7]}", f"{c[5]} / {c[8]}"]
            out.append(join_row([*c[:3], *pairs, c[9], c[10]]))
        lines[start:end] = out
    return "\n".join(lines), rows_seen


def seconds(cell):
    m = re.match(r"(< ?)?([\d.]+)", cell)
    return float(m.group(2)) if m else None


def performance_chart(rows, path):
    """Median seconds of each tool and of delierium on the same entries, log scale."""
    import matplotlib  # only to draw the chart

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    rows = [r for r in rows if seconds(r[3]) and seconds(r[6])][::-1]
    names = [re.sub(r" \(CPU time\)|`", "", r[0]) for r in rows]
    tool = [seconds(r[3]) for r in rows]
    deli = [seconds(r[6]) for r in rows]
    blue, orange, ink, grid = "#257de0", "#f47230", "#1f1f1f", "#e5e5e5"
    fig, ax = plt.subplots(figsize=(7.5, 0.42 * len(rows) + 1.2), dpi=150)
    for k, (a, b) in enumerate(zip(tool, deli, strict=True)):
        ax.plot([a, b], [k, k], color="#c8c8c8", linewidth=2, zorder=1, solid_capstyle="round")
    ax.scatter(
        tool,
        range(len(rows)),
        s=50,
        color=orange,
        zorder=2,
        label="tool",
        edgecolors="white",
        linewidths=1.5,
    )
    ax.scatter(
        deli,
        range(len(rows)),
        s=50,
        color=blue,
        zorder=2,
        label="delierium",
        edgecolors="white",
        linewidths=1.5,
    )
    ax.set_xscale("log")
    ax.set_xlim(0.0007, 1.4)
    ax.set_xticks([0.001, 0.01, 0.1, 1], ["0.001 s", "0.01 s", "0.1 s", "1 s"])
    ax.minorticks_off()
    ax.set_yticks(range(len(rows)), names, color=ink, fontsize=9)
    ax.set_xlabel(
        "median seconds per entry (log scale; < 0.001 drawn at 0.001)", color=ink, fontsize=9
    )
    ax.grid(axis="x", color=grid, linewidth=0.8)
    ax.set_axisbelow(True)
    for side in ("top", "right", "left"):
        ax.spines[side].set_visible(False)
    ax.spines["bottom"].set_color("#bdbdbd")
    ax.tick_params(axis="x", colors=ink, labelsize=8)
    ax.tick_params(axis="y", length=0)
    ax.legend(
        loc="lower center",
        bbox_to_anchor=(0.5, 1.0),
        ncol=2,
        frameon=False,
        fontsize=9,
        labelcolor=ink,
    )
    fig.tight_layout()
    fig.savefig(ROOT / path)
    plt.close(fig)


# ---------------------------------------------------------------- differences


def section_bounds(lines, level):
    """(start, end) of the sections of the given heading level."""
    starts = [i for i, line in enumerate(lines) if re.match("#" * level + " ", line)]
    for k, s in enumerate(starts):
        end = len(lines)
        for j in range(s + 1, len(lines)):
            m = re.match(r"(#+) ", lines[j])
            if (m and len(m.group(1)) <= level) or lines[j] == "---":
                end = j
                break
        if k + 1 < len(starts):
            end = min(end, starts[k + 1])
        yield s, end


def split_differences(text):  # noqa: C901  # one pass over the lines
    """The entries under each cause (####) of a tool's section go to the tool's file in
    benchmarks/differences/; the section keeps the cause, its count and explanation, and a
    link. Returns the new text and {file: text}."""
    lines = text.split("\n")
    files = {}
    tools = list(section_bounds(lines, 2))
    for start, end in reversed(tools):
        body = lines[start:end]
        if not any(line.startswith("#### ") for line in body):
            continue
        tool = body[0][3:].strip()
        name = slug(tool) + ".md"
        detail = [
            f"# {tool}: the entries that differ",
            "",
            f"Part of [BENCHMARK.md](../../BENCHMARK.md#{slug(tool)}), which explains the "
            "comparison; each entry with the equation, the dimension of its symmetry algebra "
            "(delierium's, the catalogue's) and what the tool returned.",
            "",
        ]
        new = []
        group = None
        i = 0
        while i < len(body):
            line = body[i]
            if line.startswith("### "):
                group = line[4:].strip()
                new.append(line)
                i += 1
                continue
            if not line.startswith("#### "):
                new.append(line)
                i += 1
                continue
            j = i + 1
            while j < len(body) and not re.match(r"#{1,4} ", body[j]):
                j += 1
            title = line[5:].strip()
            block = body[i + 1 : j]
            while block and not block[0].strip():
                block.pop(0)
            explanation = ""
            if block and not block[0].startswith(("|", "**", "<")):
                explanation = block.pop(0)
            while block and not block[-1].strip():
                block.pop()
            if group and f"## {group}" not in detail:
                detail += [f"## {group}", ""]
            detail += [f"### {title}", ""]
            if explanation:
                detail += [explanation, ""]
            count = re.search(r"\((\d+)\)$", title)
            if count and int(count.group(1)) > FOLD:
                detail += [
                    f"<details><summary>The {count.group(1)} entries</summary>",
                    "",
                    *block,
                    "",
                    "</details>",
                    "",
                ]
            else:
                detail += [*block, ""]
            note = f": {explanation}" if explanation else ""
            new.append(f"- [{title}]({DIFFERENCES / name}#ANCHOR-{len(detail)}){note}")
            i = j
        detail_text = "\n".join(detail).rstrip() + "\n"
        # the anchors of the causes in the file, in order
        anchors = [a for level, _, a in github_anchors(detail_text) if level == 3]
        marks = re.findall(r"#ANCHOR-\d+\)", "\n".join(new))
        joined = "\n".join(new)
        for mark, anchor in zip(marks, anchors, strict=True):
            joined = joined.replace(mark, f"#{anchor})", 1)
        # the list items one under another
        joined = re.sub(r"(\n- \[.*)\n\n(?=- \[)", r"\1\n", joined)
        joined = re.sub(r"(\n- \[.*)\n\n(?=- \[)", r"\1\n", joined)
        lines[start:end] = joined.split("\n")
        files[DIFFERENCES / name] = detail_text
    return "\n".join(lines), files


# ---------------------------------------------------------------- navigation


def link_summary(text):
    """In the summary table each tool links to its section, the number that differ to the
    section's list of them; ✅ where nothing differs."""
    heads = github_anchors(text)

    def targets(section):
        k = next((i for i, h in enumerate(heads) if h[0] == 2 and h[1] == section), None)
        if k is None:
            return None, None
        rest = heads[k + 1 :]
        end = next((i for i, h in enumerate(rest) if h[0] <= 2), len(rest))
        differ = next(
            (
                h[2]
                for h in rest[:end]
                if h[1].startswith(("Entries that differ", "Wrong generators"))
            ),
            None,
        )
        return heads[k][2], differ

    lines = text.split("\n")
    start = lines.index("## Summary")
    for i in range(start + 1, len(lines)):
        if lines[i].startswith("## "):
            break
        if not lines[i].startswith("| ") or lines[i].startswith("| tool "):
            continue
        cells = split_row(lines[i])
        label = re.sub(r"^\[(.*)\]\(.*\)$", r"\1", cells[0])
        section = SUMMARY_SECTIONS.get(label.split()[0].rstrip(","))
        if not section:
            continue
        anchor, differ = targets(section)
        cells[0] = f"[{label}](#{anchor})" if anchor else label
        last = re.sub(r"^\[(.*)\]\(.*\)$", r"\1", cells[-1]).replace(" ✅", "")
        if last == "0":
            cells[-1] = "0 ✅"
        elif differ and not last.startswith("0 wrong"):
            cells[-1] = f"[{last}](#{differ})"
        else:
            cells[-1] = last
        lines[i] = join_row(cells)
    return "\n".join(lines)


def strip_contents(text):
    """Without the table of contents and the links back to it (to build them anew)."""
    text = re.sub(r"## Contents\n.*?\n\n\n(?=## Summary)", "", text, flags=re.S)
    return text.replace("\n[↑ Contents](#contents)\n\n", "\n").replace(
        "\n[↑ Contents](#contents)\n", "\n"
    )


def table_of_contents(text):
    """A table of contents of the sections and subsections, before the summary, and a link
    back to it at the end of each section."""
    toc = ["## Contents", ""]
    for level, title, anchor in github_anchors(text):
        if 2 <= level <= 3:
            toc.append(f"{'  ' * (level - 2)}- [{re.sub(r'<[^>]+>', '', title)}](#{anchor})")
    lines = text.split("\n")
    heads = [i for i, line in enumerate(lines) if line.startswith("## ")]
    for i in reversed([*heads[1:], len(lines)]):
        j = i
        # before the rule and page break that open the next section
        while j > 0 and (
            not lines[j - 1].strip()
            or lines[j - 1] == "---"
            or lines[j - 1].startswith("<div style=")
        ):
            j -= 1
        lines[j:j] = ["", "[↑ Contents](#contents)", ""]
    text = "\n".join(lines)
    return text.replace("## Summary", "\n".join(toc) + "\n\n\n## Summary", 1)


def beautify(text):
    """The layout, for BENCHMARK.md as report.py writes it; returns the text and the
    other files ({path: text}, paths relative to the repository)."""
    text = strip_contents(text)
    text, files = split_differences(text)
    text, rows = performance_tables(text)
    if rows:
        performance_chart(rows, CHART)
        text = re.sub(
            r"(## Performance\n\n.*?\n)\n",
            rf"\1\n![Median seconds per entry, each tool "
            rf"and delierium on the same entries]({CHART})\n\n",
            text,
            count=1,
            flags=re.S,
        )
    text = link_summary(text)
    text = table_of_contents(text)
    text = align_numbers(math_equations(text))
    files = {p: align_numbers(math_equations(t)) for p, t in files.items()}
    return text, files


def write_files(files):
    (ROOT / DIFFERENCES).mkdir(parents=True, exist_ok=True)
    for path, body in files.items():
        (ROOT / path).write_text(body)


if __name__ == "__main__":
    target = Path(sys.argv[1])
    text, files = beautify(target.read_text())
    target.write_text(text)
    write_files(files)
