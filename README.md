# Recovering absolute Hodge classes from orbit averages

[Paper (PDF)](paper/absolute-hodge.pdf) · [LaTeX](paper/absolute-hodge.tex) · [Sources and contributions](paper/SOURCES.md) · [Lean proof and checks](lean/README.md)

The [MathDB submission](Submission.lean) exposes `Submission.solution` for the complex statement and `Submission.ground_field` for the general ground-field statement. Both use [ReadingSolution](lean/Bridge/ReadingSolution.lean). See the [statement correspondence](lean/Solution.md), [source archive](lean/dist/JSP001047-Lean-4.34.1.zip), [reproduction steps](lean/README.md), and [axiom reports](lean/evidence/period/SolutionAudit.log).

A proposed mathematical solution for [Deligne's absolute Hodge conjecture on MathDB](https://mathdb.com/p/u360e46bfca6/deligne-s-absolute-hodge-conjecture), JSP-001047. The target requires one rational Hodge class for the de Rham and all finite étale realizations under each embedding.

Theorem 1.1 gives a trace criterion. On a disjoint union of conjugate fibres, an orbit average retains a different translate in each component. A single blow-up of projective space puts all codimensions into its middle cohomology. Theorem 1.2 applies the criterion using recent external comparison results. Section 5 treats descent and finite adèles. Proposition 6.1 gives a uniform finite level for integral classes on every power, including torsion.

The deduction relies on the cited research results, including internal declarations in the OpenAI archive. The manuscript is offered for review. The [formal proof](lean/Bridge/ReadingSolution.lean) uses an independent moving-family argument for the comparison step. No claim of priority, external acceptance or award is made. OpenAI Codex developed and wrote the argument for this project.

To build the paper with Tectonic 0.17.0, run `cd paper && tectonic absolute-hodge.tex`.
