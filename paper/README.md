# Building the two papers

Use Python 3 and Tectonic 0.17.0. Run the following from the repository root or the extracted `tlca-1-sources` directory.

```sh
python3 scripts/build_papers.py
python3 scripts/build_papers.py --check
```

The first command builds [the main paper](strong-reduction.tex) and [the companion](fresh-variables.tex) in separate clean directories, one at a time. It writes both PDFs and `paper/tlca-1-sources.zip`. The first run may download standard TeX packages. The second command repeats the build and compares the bytes of all three outputs without replacing them.

Both articles use the shared [style](tlca.sty), [reproduction note](references.tex) and [BibTeX database](references.bib). Tectonic runs BibTeX automatically. The equations and inference rules use LaTeX directly. The ZIP includes these sources, this guide and the build script. Lean and the full Git history are unnecessary for typesetting.

## Updating the papers

Keep the editable LaTeX authoritative. For every revision, preserve the public PDF paths `paper/strong-reduction.pdf` and `paper/fresh-variables.pdf`. Update the PDF, source ZIP and repository links together.

1. Compare each claim with the checked statements, credit the original authors and identify any open steps. When a proof changes, check and commit the code first. In each affected manuscript set `\proofref` to the full verified commit and `\shortproofref` to its short form. Recheck each declaration link. The full repository includes the Lean sources and `scripts/check.py`.
2. Follow the publication rules in the repository’s `AGENTS.md`. Build cleanly, inspect every page and the bibliography, and obtain a separate reading of the revised mathematics. Test a build from the extracted ZIP.
3. Publish only the project's own work on the authorized default branch. Read back each file from GitHub, then confirm the public links and bytes at the published commit.
