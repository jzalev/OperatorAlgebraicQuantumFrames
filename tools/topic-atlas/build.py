"""Assemble the self-contained static topic atlas from a versioned browser snapshot."""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
from html import escape
import json
from pathlib import Path, PurePosixPath, PureWindowsPath
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile

# Keep the standalone release builder usable even with Python's isolated mode.
TOOL = Path(__file__).resolve().parent
if str(TOOL) not in sys.path:
    sys.path.insert(0, str(TOOL))
import manuscript
import companion_print
from citation import citation_text, checked_tex

SCHEMA = "operator-algebraic-quantum-frames/topic-atlas/v1"
STYLES = ("app.css", "pane-vendor/dockview-splitview.css", "reader_panes.css", "reader.css", "document-tree.css", "reader_render.css", "graph-key.css", "graph-interaction.css", "constellations.css", "companions.css")
SCRIPTS = (
    "atlas_encoding.js", "proof-layout.js", "graph-routing.js", "app.js", "heading-map.js", "support-network.js", "network-layout.js",
    "figure-frame.js", "five-part-network.js", "mixed-graph-data.js", "heading-curves.js", "mixed-graph-render.js",
    "constellation-art.js", "constellations.js",
    "object-views.js", "graph-key.js", "graph-interaction.js", "reader_panes.js", "reader_lean.js", "document-tree.js", "reader.js",
    "reader-search.js", "reader-highlights.js", "companions.js", "reader-navigation.js",
)
LIBRARY = "pane-vendor/dockview-core.min.noStyle.js"
LICENSE = "pane-vendor/LICENCE.md"
TEMPLATE = "viewer.html"
ART_BOOKS = ("constellation-challenge.json", "constellation-solution.json")
ART_MATH = "constellation-equations.json"
ASSETS = (TEMPLATE, "oaqf.svg", "print-template.html", "manuscript-template.tex", *STYLES, *SCRIPTS, LIBRARY, LICENSE,
          *ART_BOOKS, ART_MATH, "mathjax-LICENSE.txt")
PAYLOADS = {
    "GRAPH_DATA": "graph", "SEMANTIC_DATA": "semantic", "PRESENTATION_DATA": "presentation",
    "READER_DATA": "reader", "LEAN_SOURCES": "lean_sources", "OVERVIEW_MASTER": "overview_svg",
}
MARKER = re.compile(r"/\*([A-Z][A-Z_]+)\*/")


def compact_json(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def inline(value):
    return compact_json(value).replace("<", "\\u003c").replace("\u2028", "\\u2028").replace("\u2029", "\\u2029")


def write_bytes(destination, content):
    """Keep a prior complete artifact in place until its replacement is ready."""
    destination = Path(destination)
    destination.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=destination.parent, prefix=".atlas-", delete=False) as stream:
        temporary = Path(stream.name)
        try:
            stream.write(content)
        except BaseException:
            stream.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.replace(destination)
    finally:
        temporary.unlink(missing_ok=True)


PDF_NAME = "Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf"


def pdf_path(output):
    """Keep the project manuscript in docs. Standalone previews stay in their output folder."""
    folder = output.parent
    if folder.name == "atlas" and folder.parent.name == "docs":
        folder = folder.parent
    return folder / PDF_NAME


def pdf_link(output):
    name = "../" + PDF_NAME if pdf_path(output).parent != output.parent else PDF_NAME
    return f'<a href="{name}" target="_blank" rel="noopener">Manuscript PDF</a>'


def verification_text(text):
    """Return the two proof-checking sections embedded in the Solution reader."""
    import re
    match = re.search(r'(?ms)^## Check the Lean proof$.+?^## Check the Palomar targets$.+?(?=^## |\Z)', text)
    if match is None:
        raise ValueError("Missing the README verification instructions linked from Solution.md")
    return match[0]


def render_html(snapshot, assets, output):
    if not isinstance(snapshot, dict) or snapshot.get("schema") != SCHEMA:
        raise ValueError("Expected a topic-atlas/v1 browser snapshot")
    for key in PAYLOADS.values():
        expected = str if key == "overview_svg" else dict
        if not isinstance(snapshot.get(key), expected):
            raise ValueError(f"Invalid or missing snapshot field {key!r}")

    def source(filename):
        return (Path(assets) / filename).read_text(encoding="utf-8")

    replacements = {marker: inline(snapshot[field]) for marker, field in PAYLOADS.items() if field != "reader"}
    articles = []
    documents = {}
    for key, full_document in snapshot["reader"]["documents"].items():
        if not re.fullmatch(r"[a-z0-9-]+", key):
            raise ValueError(f"Invalid reader document ID {key!r}")
        element = "reader-article-" + key
        documents[key] = {name: value for name, value in full_document.items() if name not in ("html", "markdown")}
        documents[key]["articleElement"] = element
        article=full_document["html"]
        if key=="introduction":
            def jump(match):
                dest="cc-cosmology"+("-"+match[1] if match[1] else "")
                return f'href="#{dest}" data-visit="{dest}"'
            article=re.sub(r'href="\.\./CompanionChallenges/CosmologicalConstant/README\.md(?:#([^"]+))?"',jump,article)
        articles.append(f'<script type="application/json" id="{element}">{inline(article)}</script>')
    replacements["READER_ARTICLES"] = "\n".join(articles)
    replacements["READER_DATA"] = inline({**snapshot["reader"], "documents": documents})
    artwork = {}
    for book in ART_BOOKS:
        artwork.update(json.loads(source(book)))
    compiled = json.loads(source(ART_MATH))
    for key, (_, tex, _) in artwork.items():
        if tex not in compiled["equations"]:
            raise ValueError(f"Refresh the illustration equations for {key} with prepare-constellations.cjs")
    replacements["CONSTELLATIONS"] = inline({"items": artwork, **compiled})
    replacements["OAQF_LOGO"] = source("oaqf.svg").strip()
    replacements["APP_CSS"] = "\n".join(source(name) for name in STYLES)
    replacements["APP_JS"] = ("/* MathJax SVG glyphs, MathJax Consortium\n" + source("mathjax-LICENSE.txt")
                              + "\n*/\n" + "\n".join(source(name) for name in SCRIPTS) + "\nstartReaderAtlas();")
    replacements["PANE_LIB"] = "/* Dockview Core 8.6.0\n" + source(LICENSE) + "\n*/\n" + source(LIBRARY)
    template = source(TEMPLATE).replace("<!--PDF_LINK-->", pdf_link(output))
    expected = Counter(replacements.keys())
    if Counter(MARKER.findall(template)) != expected:
        raise ValueError("HTML template and site-builder markers disagree")
    return MARKER.sub(lambda match: replacements[match[1]], template).encode("utf-8")


ANCHOR_SCHEMA = "operator-algebraic-quantum-frames/topic-atlas/anchors/v1"


def _relative_path(value):
    path = PurePosixPath(value.replace("\\", "/"))
    if (not path.parts or path.is_absolute() or PureWindowsPath(value).drive
            or ".." in path.parts or ":" in str(path)):
        raise ValueError(f"Expected a relative source path, got {value!r}")
    return path.as_posix()


def _digest(value):
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-fA-F]{64}", value):
        raise ValueError("Expected a source SHA-256 digest")
    return value.lower()


def _at(sequence, index, label):
    if type(index) is not int or not 0 <= index < len(sequence):
        raise ValueError(f"Invalid {label} index {index!r}")
    return sequence[index]


def build_anchor_index(snapshot):
    """Use one-based source lines and optional zero-based UTF-16 columns."""
    graph = snapshot["graph"]
    reader = snapshot["reader"]
    if graph["documents"].keys() != reader["documents"].keys():
        raise ValueError("The graph and reader refer to different documents")

    nodes = {}
    for node in graph["nodes"]:
        topic_id = node["id"]
        if topic_id in nodes:
            raise ValueError(f"Duplicate graph node {topic_id}")
        nodes[topic_id] = node

    for book in reader.get("companions", []):
        for item in book["items"]:
            nodes[item["key"]] = dict(document=book["key"],kind="heading",title=item["title"],
                                       number=book["number"],line=item["line"],end_line=item["line"])
    documents = {}
    indexed_topics = set()
    fragments = set()
    for key, reader_doc in reader["documents"].items():
        graph_doc = graph["documents"][key]
        document = {"title": reader_doc["title"], "sha256": _digest(graph_doc["sha256"])}
        if graph_doc.get("source_path") is not None:
            document["source_path"] = _relative_path(graph_doc["source_path"])
        if graph_doc.get("source_base") == "atlas":
            document["source_base"] = "atlas"
        documents[key] = document
        if "guideHeadings" in reader_doc:
            document["headings"] = reader_doc["guideHeadings"]
        if "topicAliases" in reader_doc:
            document["topic_aliases"] = reader_doc["topicAliases"]
        document["topics"] = {}
        for location in reader_doc["locations"]:
            if len(location) not in (3, 4):
                raise ValueError(f"Invalid topic location in {key}")
            topic_id, fragment, line = location[:3]
            node = nodes.get(topic_id)
            if node is None or node["kind"] == "root" or node["document"] != key:
                raise ValueError(f"Unknown topic {topic_id} in document {key}")
            if topic_id in indexed_topics or not fragment or fragment in fragments:
                raise ValueError(f"Duplicate topic or invalid fragment for {topic_id}")
            if type(line) is not int or line < 1 or line != node["line"] or node["end_line"] < line:
                raise ValueError(f"Inconsistent source lines for {topic_id}")
            topic = {field: node[field] for field in ("title", "number", "kind")}
            topic.update(fragment=fragment, line=line, end_line=node["end_line"])
            if len(location) == 4:
                column = location[3]
                if type(column) is not int or column < 0:
                    raise ValueError(f"Invalid UTF-16 column for {topic_id}")
                topic["column_utf16"] = column
            document["topics"][topic_id] = topic
            indexed_topics.add(topic_id)
            fragments.add(fragment)
        if "equations" in reader_doc:
            equations = reader_doc["equations"]
            for equation in equations:
                fragment = equation["fragment"]
                alias = "eq-" + equation["number"]
                line, end = equation["line"], equation["end_line"]
                if not fragment.startswith("eq-") or fragment == alias or {alias, fragment} & fragments:
                    raise ValueError(f"Duplicate or invalid equation fragment {fragment!r} in {key}")
                if type(line) is not int or type(end) is not int or not 1 <= line <= end:
                    raise ValueError(f"Invalid equation source lines for {fragment}")
                if equation["topic"] is not None and equation["topic"] not in document["topics"]:
                    raise ValueError(f"Unknown containing topic for {fragment}")
                fragments.update((fragment, alias))
            document["equations"] = equations

    missing = {key for key, node in nodes.items() if node["kind"] != "root"} - indexed_topics
    if missing:
        raise ValueError(f"Missing reader locations for {sorted(missing)}")

    sources = snapshot["lean_sources"]
    paths = defaultdict(list)
    for path, module in sources["paths"].items():
        _at(sources["hashes"], module, "Lean module")
        paths[module].append(_relative_path(path))
    declarations = graph.get("declarations")
    if declarations is not None and declarations.get("encoding") == "indices-v1":
        declarations = {row[0] for row in declarations["rows"]}

    lean = {}
    for name, owners in sorted(reader["owners"].items()):
        profile, separator, declaration = name.partition(":")
        if not (profile and separator and declaration) or (declarations is not None and name not in declarations):
            raise ValueError(f"Unknown profile-qualified Lean declaration {name}")
        if len(owners) != len(set(owners)) or any(owner not in indexed_topics for owner in owners):
            raise ValueError(f"Invalid topic reference for Lean declaration {name}")
        source = None
        if name in sources["byId"]:
            slot = sources["byId"][name]
            module, line = _at(sources["locations"], slot, "Lean location")
            if type(line) is not int or line < 0:
                raise ValueError(f"Invalid source line for Lean declaration {name}")
            source = {
                "sha256": _digest(_at(sources["hashes"], module, "Lean module")),
                "paths": sorted(paths[module]),
                "line": line or None,
            }
        lean[name] = {"topics": list(owners), "source": source}

    return {"schema": ANCHOR_SCHEMA, "documents": documents, "lean": lean}


def read_snapshot(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


def update_introduction(snapshot, source, renderer):
    """Re-render an edited introductory document against this edition's existing links."""
    content = source.read_bytes()
    digest = hashlib.sha256(content).hexdigest()
    graph_docs = snapshot["graph"]["documents"]
    reader_docs = snapshot["reader"]["documents"]
    if "introduction" in reader_docs and graph_docs.get("introduction", {}).get("sha256") == digest:
        return

    topics, equations = {}, {}
    for key, doc in reader_docs.items():
        if key == "introduction":
            continue
        for topic_id, fragment, *_ in doc["locations"]:
            topics[fragment] = {"key": key, "id": topic_id, "fragment": fragment}
        for alias, fragment in doc.get("topicAliases", {}).items():
            topics[alias] = topics[fragment]
        for equation in doc.get("equations", ()):
            fragment = equation["fragment"]
            target = {"key": key, "fragment": fragment}
            for alias in equation.get("aliases", ()):
                equations.setdefault(alias, target)
            if "legacy_number" in equation:
                equations.setdefault("eq-" + equation["legacy_number"], target)
            equations[fragment] = equations["eq-" + equation["number"]] = target
    payload = {
        "documents": {"introduction": {
            "markdown": content.decode("utf-8-sig"), "sourceUri": source.resolve().as_uri(), "anchors": [],
        }},
        "references": {"topics": topics, "equations": equations},
    }
    result = subprocess.run(["node", str(renderer), "--locations", "--with-references"],
                            input=compact_json(payload).encode("utf-8"), capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr.decode("utf-8", errors="replace").strip())
    rendered = json.loads(result.stdout)["introduction"]
    reader_docs["introduction"] = {"title": "Introduction", **rendered, "locations": []}
    graph_docs["introduction"] = {"sha256": digest, "source_path": "docs/Introduction.md"}


def render_print_edition(snapshot, assets, output):
    """Assemble the full reading order using the same rendered articles and fragment targets."""
    documents = snapshot["reader"]["documents"]
    chapters, links, page_names = [], [], []
    order=list(manuscript.ORDER)+[book["key"] for book in snapshot["reader"].get("companions",[])]
    for key in order:
        if key not in documents:
            continue
        title = documents[key]["title"]
        label = title[len("Solution · "):] if title.startswith("Solution · ") else title
        links.append(f'<a href="#book-{key}">{escape(label)}</a>')
        # The atlas embeds a Lean-source viewer. A standalone manuscript keeps
        # the printed citation, avoiding a PDF link to the builder's local disk.
        article = manuscript.print_body(key, documents[key]["html"])
        if key=="introduction":
            for label in (manuscript.SUBTITLE,manuscript.AUTHOR+" · "+manuscript.DATE):
                article=article.replace("<p><strong>"+label+"</strong></p>","",1)
            article=re.sub(r'href="\.\./CompanionChallenges/CosmologicalConstant/README\.md(?:#([^"]+))?"',
                    lambda m: 'href="#'+("passage-cc-cosmology-"+m[1] if m[1] else "book-cc-cosmology")+'"',article)
        if key == "introduction":
            article = re.sub(r'^<h1 id="([^"]+)">Introduction</h1>', r'<span id="\1"></span>', article)
        elif (key == "challenge" or (key == "part-i" and "solution" not in documents)) and article.startswith(('<a id=', '<h2>')):
            article = "<h1>" + ("Challenge" if key == "challenge" else "Solution") + "</h1>" + article
        article = re.sub(r'(<a\b[^>]*?) href="(?!#|https?://|mailto:)[^"]*"', r'\1',
                         article, flags=re.IGNORECASE)
        chapters.append(f'<article class="print-document" id="book-{key}" style="page:book-{key}"'
                        f' aria-label="{escape(title, quote=True)}">{article}</article>')
        page_names.append('@page book-' + key + ' { @top-right { content:' + json.dumps(title, ensure_ascii=False)
                          + '; font:9pt Cambria,Georgia,serif; color:#526760; } }')
    template = (Path(assets) / "print-template.html").read_text(encoding="utf-8")
    template = template.replace("<!--OAQF_MARK-->", (Path(assets) / "oaqf.svg").read_text(encoding="utf-8").strip())
    for field in ("TITLE", "SUBTITLE", "AUTHOR", "DATE"):
        template = template.replace("@@" + field + "@@", escape(getattr(manuscript, field)))
    return (template.replace("<!--PRINT_PAGE_NAMES-->", "\n".join(page_names))
            .replace("<!--PDF_LINK-->", pdf_link(output))
            .replace("<!--PRINT_CONTENTS-->", "\n".join(links))
            .replace("<!--PRINT_NAVIGATION-->", "\n".join(links))
            .replace("<!--PRINT_DOCUMENTS-->", "\n".join(chapters)).encode("utf-8"))


COMPANIONS = ("atlas-anchors.json", "notation-guide.md", "print.html",
              PDF_NAME, manuscript.BASENAME + ".tex")


def publish_edition(files):
    """Restore the last edition if a locked output interrupts replacement."""
    original = {path: path.read_bytes() if path.is_file() else None for path in files}
    changed = []
    try:
        for path, data in files.items():
            write_bytes(path, data)
            changed.append(path)
    except BaseException:
        for path in reversed(changed):
            if original[path] is None:
                path.unlink(missing_ok=True)
            else:
                write_bytes(path, original[path])
        raise


def write_site(snapshot, assets, output, *, tex_work=None, companions=None, before_publish=None):
    """Prepare the complete edition before replacing the public viewer or PDF."""
    index_path = output.with_name("atlas-anchors.json")
    if output.name.lower() in {name.lower() for name in COMPANIONS}:
        raise ValueError("Choose a viewer filename distinct from the generated companion files")
    page = render_html(snapshot, assets, output)
    printable = render_print_edition(snapshot, assets, output)
    index = json.dumps(build_anchor_index(snapshot), ensure_ascii=False, indent=2, allow_nan=False)
    source, figures = companion_print.full_source(snapshot, assets)
    work = tex_work or TOOL / "tmp/tex-local"
    if work.resolve() == output.parent.resolve():
        raise ValueError("Use a separate work directory for pdfLaTeX")
    companion_print.prepare_figures(work, figures)
    data = manuscript.compile_pdf(source, work)
    files = {pdf_path(output): data,
             output.with_name(manuscript.BASENAME + ".tex"): checked_tex(source, data)}
    guide = snapshot["reader"]["documents"].get("notation", {}).get("markdown")
    if guide is not None:
        files[output.with_name("notation-guide.md")] = guide.encode("utf-8")
    files[index_path] = (index + "\n").encode("utf-8")
    files[output.with_name("print.html")] = printable
    files.update({output.parent/name:data for name,data in figures.items()})
    files.update(companions or {})
    files[output] = page
    if before_publish:
        before_publish()
    publish_edition(files)
    print(f"Built {output} and {pdf_path(output)} ({len(data):,} bytes)")


def verify_sources(snapshot, root):
    """Require the same book text and Lean source bytes used for this edition."""
    if snapshot["readme_citation"] != citation_text(root):
        raise ValueError("The README citation changed during the build. Rebuild the manuscript.")
    def source(path, digest):
        f = (root / _relative_path(path)).resolve()
        if not f.is_relative_to(root) or not f.is_file() or hashlib.sha256(f.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Different or missing source {path}. Rebuild the atlas capture for a changed edition.")

    # Only the proof instructions are captured. The citation is typeset afresh.
    instructions = verification_text((root / "README.md").read_text(encoding="utf-8-sig"))
    if hashlib.sha256(instructions.encode()).hexdigest() != snapshot["verification_section_sha256"]:
        raise ValueError("README proof instructions changed. Rebuild the atlas capture for the Solution reader.")
    for doc in snapshot["graph"]["documents"].values():
        if doc.get("source_base") != "atlas":
            source(doc["source_path"], doc["sha256"])
    lean = snapshot["lean_sources"]
    for path, position in lean["paths"].items():
        expected = _at(lean["hashes"], position, "Lean file")
        if hashlib.sha256(_at(lean["modules"], position, "embedded Lean file").encode("utf-8")).hexdigest() != expected:
            raise ValueError(f"Embedded source differs from its recorded hash for {path}")
        source(path, expected)


def check_output(snapshot, assets, output):
    """Compare each published text file with a fresh render, keeping its original build date."""
    from datetime import date
    def same(path, data):
        if path.read_bytes() != data:
            raise ValueError(f"Rebuild the reader. The file {path.name} differs from this edition.")

    same(output, render_html(snapshot, assets, output))
    same(output.with_name("print.html"), render_print_edition(snapshot, assets, output))
    anchors = json.dumps(build_anchor_index(snapshot), ensure_ascii=False, indent=2, allow_nan=False)
    same(output.with_name("atlas-anchors.json"), (anchors + "\n").encode("utf-8"))
    same(output.with_name("notation-guide.md"), snapshot["reader"]["documents"]["notation"]["markdown"].encode("utf-8"))
    tex = output.with_name(manuscript.BASENAME + ".tex")
    stamp = re.search(r"\\newcommand\{\\atlasBuildDay\}\{(\d{4}-\d\d-\d\d)\}", tex.read_text(encoding="utf-8"))
    if not stamp:
        raise ValueError("Missing TeX edition date")
    pdf = pdf_path(output).read_bytes()
    source, figures = companion_print.full_source(snapshot, assets, build_day=date.fromisoformat(stamp[1]))
    for name,data in figures.items():same(output.parent/name,data)
    same(tex, checked_tex(source, pdf))
    if not pdf.startswith(b"%PDF-") or not pdf.rstrip().endswith(b"%%EOF"):
        raise ValueError("Missing or incomplete manuscript PDF")
    print("Checked the reader, print edition, TeX, index, notation, PDF envelope and",
          len(snapshot["lean_sources"]["paths"]), "Lean source files.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare this edition with the checked-in sources and rendered files")
    parser.add_argument("--snapshot", type=Path, default=TOOL / "edition.json.gz", help="Trusted reader edition")
    parser.add_argument("--source-root", type=Path, default=TOOL.parents[1], help="Root containing the Markdown and Lean files")
    parser.add_argument("--tex-work", type=Path, help="Directory for temporary LaTeX output")
    parser.add_argument("--output", type=Path, default=TOOL.parents[1] / "docs/atlas/index.html", help="Output HTML")
    args = parser.parse_args()
    snapshot = read_snapshot(args.snapshot)
    root = args.source_root.resolve()
    snapshot["readme_citation"] = citation_text(root)
    verify_sources(snapshot, root)
    if args.check:
        check_output(snapshot, TOOL / "src", args.output)
    else:
        write_site(snapshot, TOOL / "src", args.output, tex_work=args.tex_work,
                   before_publish=lambda: verify_sources(snapshot, root))


if __name__ == "__main__":
    main()
