"""Build a concordance of the guide's written symbols in the captured manuscripts."""
from bisect import bisect_right
from collections import defaultdict
import re


# Match the same TeX delimiters as the reader. A code example is never a use.
SPANS = re.compile(
    r"(?P<fence>^ {0,3}(?P<ticks>\x60{3,}|~{3,})[^\n]*\n[\s\S]*?^ {0,3}(?P=ticks)[ \t]*(?=\n|$))"
    r"|(?P<code>(?P<back>\x60+)[^\n]*?(?P=back))"
    r"|\\\[(?P<bracket>[\s\S]*?)\\\]|\\\((?P<paren>[\s\S]*?)\\\)"
    r"|(?<!\\)\$\$(?P<display>[\s\S]*?)(?<!\\)\$\$"
    r"|(?<![\\$])\$(?![\s$])(?P<inline>(?:\\.|[^\\$\n])+?)(?<!\\)\$",
    re.MULTILINE,
)
STYLE = r"mathcal|mathbb|mathbf|mathrm|mathfrak|mathsf|mathscr|boldsymbol|widehat|widetilde|overline|hat|tilde|bar|vec"
COMMAND = r"\\[a-zA-Z]+"
ATOM = re.compile(r"\\(?:operatorname|text|"+STYLE+r")\{[^{}]*\}|"+COMMAND+r"|[^\s]")


def math_runs(markdown):
    for match in SPANS.finditer(markdown):
        for group in ("bracket", "paren", "display", "inline"):
            tex = match[group]
            if tex is not None:
                yield match.start(), match.end(), tex
                break


def tokens(tex):
    """Preserve styled letters and command boundaries, ignoring TeX spacing."""
    tex = re.sub(r"\\(?:vert|lvert|rvert|mid)\b", "|", tex)
    tex = re.sub(r"\\(?:left|right|big[lrm]?|Big[lrm]?|bigg[lrm]?|Bigg[lrm]?|quad|qquad)\b|\\[,;:! ]", "", tex)
    tex = re.sub(r"\\("+STYLE+r")(?![a-zA-Z])\s*(?:\{\s*([A-Za-z0-9]|"+COMMAND+r")\s*\}|([a-zA-Z]|"+COMMAND+r"))",
                 lambda m: "\\" + m[1] + "{" + (m[2] or m[3]) + "}", tex)
    tex = re.sub(r"([_^])\s*\{\s*([A-Za-z0-9]|"+COMMAND+r")\s*\}", r"\1\2", tex)
    return tuple(ATOM.findall(tex))


def glossary_forms(guide):
    """Read the mathematical forms in the symbol column of the guide's tables."""
    entries = {}
    contexts = defaultdict(set)
    for line in guide.splitlines():
        if not line.startswith("|"):
            continue
        spans = list(math_runs(line))
        if not spans:
            continue
        # A vertical bar in a Liouville ket or a norm belongs to its math span.
        masked = list(line)
        for start, end, _ in spans:
            masked[start:end] = " " * (end - start)
        cell_end = "".join(masked).find("|", 1)
        row = set()
        for start, _, tex in spans:
            if 0 < start < cell_end:
                form = tokens(tex)
                if form:
                    entries.setdefault(form, tex)
                    row.add(form)
        for form in row:
            if len(form) == 1 and re.fullmatch(r"[A-Za-z]", form[0]):
                contexts[form].update(other for other in row if len(other) > 1 and form[0] in other)
    return entries, contexts


def symbol_order(tex):
    """File plain and decorated forms under their visible base symbol."""
    base = re.sub(r"\\(?:"+STYLE+r"|operatorname|left|right|lvert|rvert|vert|mid)\b", "", tex)
    names = [part.lstrip("\\") for part in re.findall(r"\\[A-Za-z]+|[A-Za-z0-9]", base)]
    return ((names[0] if names else "").casefold(), "".join(names).casefold(), tex)


def symbol_index(guide, documents):
    entries, contexts = glossary_forms(guide)
    by_first = defaultdict(list)
    for form in entries:
        by_first[form[0]].append(form)
    hits = defaultdict(dict)
    for doc_key, doc in documents.items():
        source = doc["markdown"]
        starts = [0] + [m.end() for m in re.finditer(r"\n", source)]
        headings = [a for a in doc["anchors"] if not a["inline"]]
        lines = [a["line"] for a in headings]
        for offset, _, tex in math_runs(source):
            line = bisect_right(starts, offset)
            heading = bisect_right(lines, line) - 1
            if heading < 0:
                continue
            values = tokens(tex)
            found = set()
            for pos, value in enumerate(values):
                for form in by_first.get(value, ()):
                    if values[pos:pos + len(form)] == form:
                        found.add(form)
            for form in found:
                if not contexts.get(form) or not contexts[form].isdisjoint(found):
                    hits[form].setdefault(doc_key, headings[heading])
    order = sorted(entries, key=lambda form: symbol_order(entries[form]))
    rows = []
    for form in order:
        if not hits[form]:
            continue
        references = []
        for doc_key, anchor in hits[form].items():
            label = anchor["number"]
            if doc_key != "challenge":
                label = "Solution setup" if label == "Setup" else "S." + label
            references.append((doc_key, f"[{label}](index.html#{anchor['anchor']})"))
        challenge = next((link for key, link in references if key == "challenge"), "—")
        solution = ", ".join(link for key, link in references if key != "challenge") or "—"
        display = re.sub(r"(?<!\\)\|", r"\\vert ", entries[form])
        rows.append(f"| ${display}$ | {challenge} | {solution} |")
    if not rows:
        raise ValueError("No glossary symbols matched the captured manuscript math")
    return "\n".join([
        "## Symbol index", "",
        "Each link opens the passage containing the first matching formula in the Challenge or a Solution part. "
        "The index matches the written forms in the guide’s tables, including their decorations and indices. "
        "For a single letter listed alongside an expression containing it, the link points to that expression. "
        "A letter can have different meanings in different passages.", "",
        "| Written form | Challenge | Solution |", "| --- | --- | --- |", *rows,
    ]) + "\n"


def compile_guide(guide, documents):
    guide = guide.rstrip().replace("](#topic-", "](index.html#topic-")
    return guide + "\n\n" + symbol_index(guide, documents)
