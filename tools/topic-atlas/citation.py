"""Typeset the repository README citation on the title page."""
import hashlib
import re

from manuscript import literal


def citation_text(root):
    text = (root / "README.md").read_text(encoding="utf-8-sig")
    headings = list(re.finditer(r"(?im)^##[ \t]+Cite as[ \t]*$", text))
    if len(headings) != 1:
        raise ValueError("Expected one '## Cite as' heading in README.md")
    body = re.split(r"(?m)^#{1,6}[ \t]+", text[headings[0].end():], 1)[0].strip()
    if not body:
        raise ValueError("The README citation is empty")
    return body


def _words(value):
    parts = re.split(r"\*([^*\n]+)\*", value)
    return "".join(r"\textit{" + literal(s) + "}" if i % 2 else literal(s)
                   for i, s in enumerate(parts))


def _link(url, label):
    # A relative link on the title points to this PDF itself in the README.
    if url.startswith("docs/") and url.lower().endswith(".pdf"):
        return _words(label)
    if not re.fullmatch(r"https?://[^\s{}\\<>]+", url):
        raise ValueError("Unsupported link in the README citation")
    # Keep the identifier visible to a reader of a paper copy.
    for pattern, prefix in [(r"https?://(?:dx\.)?doi\.org/(.+)", "DOI"),
                            (r"https?://arxiv\.org/abs/(.+)", "arXiv")]:
        match = re.fullmatch(pattern, url, re.I)
        if match and match[1] not in label:
            label = (label.strip() or prefix) + " " + match[1]
    return r"\href{" + literal(url) + "}{" + _words(label) + "}"


def _paragraph(text):
    # Linked text, bare URLs, DOI strings and arXiv identifiers.
    tokens = re.compile(r"\[([^\]\n]+)\]\(([^)\s]+)\)|https?://[^\s<>]+"
                        r"|\b10\.\d{4,9}/[-._;:/A-Z0-9]+|\barXiv:\s*\d{4}\.\d{4,5}(?:v\d+)?", re.I)
    result = []
    pos = 0
    for match in tokens.finditer(text):
        result.append(_words(text[pos:match.start()]))
        if match[1]:
            result.append(_link(match[2], match[1]))
            pos = match.end()
        else:
            display = match[0].rstrip(".,;:)")
            url = display
            if display.startswith("10."):
                url = "https://doi.org/" + display
            elif display.lower().startswith("arxiv:"):
                url = "https://arxiv.org/abs/" + display.split(":", 1)[1].strip()
            result.append(_link(url, display))
            pos = match.start() + len(display)
    return "".join(result) + _words(text[pos:])


def citation_tex(text):
    paragraphs = [_paragraph(" ".join(p.split())) for p in re.split(r"\n\s*\n", text)]
    return r"""\par\vfill
\noindent\begin{minipage}{\linewidth}
{\color{Mist}\rule{\linewidth}{.55pt}}\par
\vspace{2pt}
{\color{Pine}\bfseries Cite as\par}
\small\color{Quiet}\raggedright\setlength{\parskip}{3pt}
""" + "\n\\par\n".join(paragraphs) + r"""
\atlasRepository
\end{minipage}\par"""


def checked_tex(source, pdf):
    """Bind the checked-in standalone TeX source to its typeset PDF."""
    return (source.rstrip() + "\n% PDF SHA-256: " + hashlib.sha256(pdf).hexdigest() + "\n").encode("utf-8")
