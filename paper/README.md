# Paper updates

Both papers are maintained as editable LaTeX. Keep the source, shared style, references, compiled PDFs and the direct links in the main README together on the public default branch. Use this checklist for every revision.

1. Compare each claim with the checked Lean statements. Credit prior proof authors, distinguish the manuscript versions, and state any unverified parts.
2. Build both PDFs from clean source. Inspect each page and the bibliography. Run the Lean checks whenever the underlying proof or its verification changes.
3. Publish only the project’s own work. Check the default branch, then read back each source and PDF on GitHub. Confirm the links and bytes at the published commit before marking the update complete.

Run `python3 scripts/build_papers.py` from the project root with Python 3 and Tectonic 0.17.0 installed. The build uses one process at a time. The first run may fetch standard TeX packages. Use `python3 scripts/build_papers.py --check` to rebuild and compare with the committed PDFs.

The two sources use `tlca.sty` and `references.tex` in this directory. The equations and diagrams are typeset directly in LaTeX. No external images or reference manager are needed.

Each PDF links to the Lean revision it describes. When the proofs change, check and commit the code first. Set `\proofref` to that full commit and `\shortproofref` to its short form. The main paper uses the values in `tlca.sty`. The companion sets its own pair in `fresh-variables.tex`.
