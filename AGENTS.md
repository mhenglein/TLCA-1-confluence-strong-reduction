# Publication and verification rules for TLCA 1

These instructions apply to both current papers, all future updates, companions and appendices. Preserve stricter research and review requirements.

## Manuscripts

- Maintain the editable LaTeX in `paper/` as the authority. Keep the existing public PDF and source paths. The PDF is the reading copy. Keep the README concise, with the question, status, contribution, credit, limits, links and reproduction commands. Preserve earlier links when retiring duplicate material.
- Use the standard single-column 11 pt A4 article, margins near 3 cm, black text, Latin Modern or Computer Modern with matching mathematics, justified paragraphs and natural indents. Use a conventional title, author, date and abstract. Keep hyperlinks unobtrusive. Use simple page numbers and natural pagination. Avoid banners, shaded panels, decorative rules, colour, manual page layouts, forced page counts and repeated disclosures.
- Use numbered sections and subsections. Use semantic AMS theorem, proof, definition, example and remark environments. Align derivations and inference rules in math mode. Use automatic labels, references, citations and a shared BibTeX database. Prefer standard packages and limit macros to notation and shared semantics.
- State the result and mathematical idea early. Make each proof intelligible independently of Lean. Include motivating examples, prior work, qualifications and open questions. Collect formal names, direct declaration links, assumptions and reproduction steps in a verification section or appendix.
- Preserve the author, date provenance and AI disclosure. Credit earlier authors. Distinguish prior results, verified reconstructions, repairs, extensions, provisional ideas and unproved claims. Do not claim priority or independent human review without evidence. Preserve all hypotheses, quantifiers, dependency directions, counterexamples and source-version limits.

## Checks and publication

1. Inspect tracked, untracked and ignored work, branches, active writers, issues and pull requests. Coordinate one writer per file. Preserve unrelated changes. Use only this project and its own temporary directories. Keep builds bounded on shared hosts.
2. Compare the manuscript with its predecessor and the actual formal statements. Have a separate reader assess mathematical fidelity and readability. Resolve concerns and recheck changed material. Preserve both confluence routes, exact axiom reports and dependency audits. Avoid admissions, hidden hypotheses and circular proofs.
3. Verify the relevant pinned Lean revision with `LEAN_NUM_THREADS=2 python3 scripts/check.py`. Run from clean sources and retain the evidence. Keep the two primary proofs independent of lambda-calculus confluence. Check all declaration links against the intended commit.
4. Follow [the build instructions](paper/README.md). Build from clean source, render and visually inspect every page, and check equations, line breaks, page transitions, references, citations, links and fonts. Resolve missing glyphs, overflow and significant warnings. Verify both PDFs and the standalone source ZIP reproduce from the staged inputs. Keep the downloadable archive synchronized with the sources and build script.
5. When authorized to publish, integrate only reviewed work into the public default branch. Verify the exact commit, README links, public PDFs, sources and ZIP by reading them back. Leave third-party texts, temporary output and private data out of Git. Record results, limitations and evidence here in the repository and in the coordinating thread only. Do not send cross-thread reports. Give these constraints to any reviewers.
6. Publication to another service, contacting researchers, a journal submission, a preprint upload or a change in authorship needs separate authorization.

## Branch hygiene

Branch from current `origin/main` rather than stacking new branches on top of another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, or keep pushing consecutive steps of a speculative route to the same branch. If more than 5 unmerged worker branches accumulate, integrate and retire ready branches before opening new ones.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.
