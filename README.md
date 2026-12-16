# Bartnik splitting conjecture

**[An Alternative Proof of Bartnik’s Cosmological Splitting Conjecture via Busemann Functions and Center Manifolds](paper/Bartnik_proof_note.pdf)**  
Rong-Zhen Guo, Bao-Zong Wang and Kai Liu

The manuscript constructs a timelike line by comparing two normalized distances. The delicate point is to exclude maximizing sequences that approach a null boundary. This repository contains the [paper source](paper/Bartnik_proof_note.tex) and Lean checks of selected arguments in the four-dimensional proof.

**Scope.** The most comprehensive Lean result gives simultaneous distance equalities on a pair of curves under explicit hypotheses. The spacetime construction and the splitting theorem remain paper arguments. The formal checks do not establish the full conjecture or the extension to other dimensions.

## Read the mathematics

- [Statement map](verification/proof-map.md) links all 20 numbered statements to the relevant TeX passages, selected Lean declarations and remaining mathematical inputs.
- [Assumptions and conclusion](verification/assumptions.md) explains the quantifiers in [maximizing_pair](lean/main/BartnikCheck/DistanceLine.lean#L42), three potentially circular inputs, and a difference between the turning-point proofs.
- [Audit groups](verification/groups.md) and [declaration index](verification/declarations.md) distinguish the dependencies of the main result from separate checks. The [group data](verification/groups.json) are machine readable.
- [Verification report](verification/report.md) describes the reference run and the checks needed to reproduce it.

## Reproduce the checks

From the repository root use Python 3.9 or later, Bash, Git and Lean via elan. Both projects pin Lean 4.30.0 and the same mathlib revision. Use a UTF-8 environment. On first use allow network access for the toolchain, locked packages and mathlib cache. An existing complete package cache can also be used. Run the commands in a disposable checkout if you wish to retain earlier local logs.

    python3 scripts/check.py
    bash scripts/verify.sh

The first command checks the snapshot and links without invoking Lean. The second builds both libraries, runs the axiom checks, traverses the main dependency graph, replays project modules and compares the new inventories with the reference. It writes verification.json and logs inside each Lean directory. The files under verification/ remain unchanged. For a deliberately edited snapshot run the individual project checks described in the report.

To typeset the paper separately with pdfLaTeX and BibTeX, use a full TeX Live installation and run

    bash scripts/paper.sh

Output goes to build/paper/. The script checks that the auxiliary files stabilize and compares the bibliography with the supplied BBL. If Poppler is installed, it also compares the extracted text, including page breaks. Different font or TeX versions may change pagination.

## Authorship and scope of distribution

See “Author contributions and use of AI” on page 53 for the division of work, including autonomous mathematical exploration, selective Lean formalization, review and drafting. Please cite the manuscript by its title and authors. No repository URL, publication identifier or priority claim is assumed. No separate redistribution license is specified for this snapshot.
