# Topic and proof atlas

This tool builds a static explorer for the Introduction, Challenge, Solution overview, five Solution parts and Notation. Its graph links the Challenge and Solution topics to rendered Markdown and captured Lean declarations.

The atlas opens to the Introduction. On desktop, the graph occupies the left third and the text and Contents tree share the right. On a phone the map sits above the text. Challenge headings cluster on the left of the map, Solution headings on the right, with links between corresponding topics. Fold or expand **Reading the graph** to change how much space the legend uses.

Select a Challenge or Solution heading in **Contents** to read its passage and focus the graph on its branch. The searchable tree can dock beside the reader, in the left sidebar or in a separate window. Select a Lean diamond or its dashed connection to read the associated passage and access the captured Lean source.

**Search** (or `/`) finds text and equation numbers across all nine reader documents. Choose a result and use the arrows beside the match count or F3 and Shift+F3 to move through the results. The two toolbar chevrons go back and forward through your reading history.

Open **Bookmarks** to save your reading position in this browser. If storage is unavailable, bookmarks last for this visit. **Highlights** opens a selection of mathematical passages. Choose one to read it and focus the graph. **Show highlights on the graph** reveals their paths in the overview and marks the selected nodes in gold.

The Introduction starts folded in Contents, with its Abstract visible in the reader. Solution starts open to the five parts. Expand Part I to find S.I.0 Setup, then expand Setup for S.I.0.1 Compatible completions and S.I.0.2 The forward step. Hover over a heading for its full title. Dragging it moves its descendants too.

Use the arrows beside the page selector or below the text to move through Introduction, Challenge, the Solution overview, Parts I–V and Notation. **Graph** and the chevron beside **Fit graph** fold the map into the left edge. Click the left strip to restore it.

The opening map shows levels 1–3 beneath the level-zero **Challenge** and **Solution** nodes. Warm six-point stars mark Challenge headings and cool four-point stars mark Solution headings. Solid branches taper with depth. Grey dotted **Challenge–Solution links** show recorded connections behind the hierarchy. Introduction, Outline and the Notation guide stay in the reader.

Open **Graph settings** to change the heading levels. A link from a hidden topic moves to the closest displayed parent. **Automatic for selection** shows the main headings until you select a topic. **Lean implementation** starts at **Endpoints**. The map adjusts to the pane and the active layers. A line may bend to clear a dot, a label or another connection along the same path.

In dense overviews, dotted curves from one Challenge section to one Solution part share the middle of their path. Hover over a title or give its star keyboard focus to trace the links for that heading and its descendants. Open a branch to see individual connections.

**Graph settings → Constellations** defaults to **Art + equations**. A focused heading shows its equation. If it has no child headings, its drawing appears too. The Challenge and Solution roots stay clear. Direct children have drawings centred on their stars. Grandchildren have SVG equations nearby. Deeper headings have no background artwork. Hover or keyboard focus brings the corresponding drawing or equation forward. Choose **Art only**, **Equations only**, **On hover** or **Off** to reduce the artwork. **Tools → Section illustrations** opens the gallery, where you can see both elements for each heading, save an individual SVG or read its source passage. The diagrams illustrate the concepts. They do not provide proof evidence.

The two files `src/constellation-{challenge,solution}.json` associate stable IDs with a diagram, a short mathematical excerpt and a caption. Review these choices when changing the manuscript. New headings without entries remain visible in the graph. To compile changed TeX, run `node prepare/prepare-constellations.cjs src path/to/mathjax-3.2.2` from this directory before building. The checked-in glyph cache avoids a separate MathJax step for ordinary builds.

Double-click or double-tap to open the branch and directly linked passages. The ancestor path stays in Contents. The heading filter counts the focused heading as level 1. The separate art control counts it as level 0. Use **← Back** to retrace nested branches or **← Overview** to restore the previous map, heading levels and reading position. **Tools** contains the graph exports, including **Overview PNG** for the five-part figure with a heading count for each part.

## Repository layout

```text
tools/topic-atlas/
  build.py              Static page and article builder
  manuscript.py         Reader-to-LaTeX conversion and article metadata
  src/manuscript-template.tex  Article design
  src/                  Viewer, graph renderers, styles and HTML template
    pane-vendor/        Dockview Core 8.6.0 and its MIT license
  prepare/              Markdown rendering, graph encoding and proof layout
docs/
  Introduction.md       Editable introduction and abstract
  Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf   Typeset article
  atlas/
    index.html          Generated site
    atlas-anchors.json  Generated passage and Lean correspondence index
    notation-guide.md   Guide with its generated symbol index (when captured)
    print.html          Browser print edition
    operator-algebraic-quantum-frames.tex   Standalone LaTeX source
```

## Reading controls

The **Solution** overview links to all five parts. Under **The formal proof**, follow the README link to read the verification commands offline. The two source folder links open the Lean file selector at the corresponding folder.

Use **A−** and **A+** in the reader to resize the text, equations and tables from 80% to 200%. Click the percentage to return to 100%. The graph and Contents keep their own sizes. The browser remembers the text size when local storage is available.

Click a heading in **Contents** or a star on the graph to read its section. To make more room for the map, close the graph tips with **×**. Restore them with **Tools → Show graph tips**.

## Offline reading

Extract the entire archive before opening `index.html` at the repository root or `docs/atlas/index.html` in a modern browser. Reading the documents and viewing Lean source files requires no server, installation or network connection. **Tools → Lean source files** opens a file selector. The first two choices are `Challenge.lean` and `Solution.lean`. Citations in the manuscript open the associated Lean source at the cited line when one is specified. **Tools → Manuscript PDF** opens the [full manuscript](../../docs/Zalev-2026-Operator-Algebraic-Quantum-Frames.pdf) in `docs/`.

## Checking the reader

Run this command from the repository root with Python 3.10 or later.

```sh
python -B tools/topic-atlas/build.py --check
```

This command checks the hashes of the manuscript and Lean files used in the reader, compares the generated HTML, anchor index, notation guide and LaTeX with a fresh render, and checks the PDF header and trailer. For mathematical verification, follow the Lean instructions in the [repository README](../../README.md).

## Rebuilding this edition

The title page takes its citation from the “Cite as” section of the [repository README](../../README.md). Edit that section once and rebuild the PDF with the command below. The citation accepts Markdown links, DOI identifiers and arXiv identifiers. The title link to the local PDF becomes italic text on paper. The build keeps DOI and arXiv links clickable and prints their identifiers. Use the check command above to detect a stale citation or a mismatched PDF.

The included `edition.json.gz` contains the rendered Markdown and MathML, a copy of each listed Lean module, the heading map and the links to its declarations. The reader uses these copies to work from a local file. The package also includes the JavaScript, styles, illustrations and typesetting templates.

The following command builds the HTML and PDF from the included edition. It requires Python 3.10 or later and pdfLaTeX with Latin Modern, AMS math and symbols, mathrsfs, graphicx, microtype, booktabs, longtable, array, needspace, xcolor, geometry and hyperref.

```sh
python -B tools/topic-atlas/build.py
```

The build checks source hashes before publishing. Edited mathematical sources require a fresh edition, including current theorem dependencies. The `prepare/` directory contains the Markdown renderer and layout helpers. The ordinary rebuild uses the captured rendering directly and needs no Node.js installation.

