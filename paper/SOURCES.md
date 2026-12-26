# Sources, contribution and verification

The paper was developed and written by OpenAI Codex at the direction of the GitHub account [dawncx0825](https://github.com/dawncx0825). The argument underwent separate AI reviews. Independent human review remains open.

## Contribution of this manuscript

- Theorem 1.1, pp. 2–4, proves a two-way criterion using finite dyadic orbits and their averages. It recovers transport under a specified embedding by projecting a rescaled average to a labelled component. The explicit exceptional-divisor maps put the tests for all codimensions of a given variety in the middle degree of one rational variety.
- Lemma 4.1 uses the mean of a finite algebraic orbit. Rationality of the individual orbit elements is unnecessary for this step.
- Theorem 1.2, with the input checks on pp. 4–9, gives our proposed deduction for the full problem. The uniform integral consequence in Proposition 6.1 on p. 10 uses finite coefficient operations on products to include torsion.

The proof uses standard induction of Galois representations, the self-intersection and projective bundle formulas, comparison theorems, resolution of singularities and the global invariant cycle theorem. See the bibliography and the links in the PDF for the precise sources. No priority claim is made for the conjecture or for these standard methods.

## Prior work and external inputs

- [Fu, Theorem A](https://hexagonmath.org/2612.01938v1) already claims the full conclusion. [Goel, v3](https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/b0c706f1fcc0ee64f82f31828de2fc7b57bd26f6) treats de Rham and the prime two. [Barez, Theorem C](https://hexagonmath.org/2612.04513v1) obtains simultaneous transport under an affine monodromy input and explains how to read the source archive for that input.
- [Zhang and Yang](https://hexagonmath.org/2612.01726v1) supply the finite-orbit argument. Section 3 checks the use of their hypotheses A1 and A2 against [OpenAI, Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf). We use the latter's results as external mathematics.
- Section 4 reads [E.CommonTheorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/E/CommonDefs.lean) and [B.InvariantVectorComparison](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/B/InvariantVector.lean) for the twisted cohomology of a smooth projective scheme over the rationals. Their mathematical content and the identification with standard cohomology are essential dependencies. See also [Inputs.invariant](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/G/Core.lean#L61-L87).

## Reproducing the source audit

Use a Git checkout of [openai/math](https://github.com/openai/math) containing the objects for `25d68c071b4859f800ddbe07a3d51f37830104d2`. Its toolchain is Lean v4.34.1. From this directory run

```sh
python3 audit_upstream.py /path/to/openai-math > local-audit.txt
diff -u audit.txt local-audit.txt
```

The script reads Git objects at the fixed revision. It follows textual OAI imports, lists token matches including comments and checks explicit assembly references. The recorded scan found 4,594 modules. The two comparison roots together reached 244 explicit assembly declarations including the roots. The listed token matches were in comments. This is a source inspection only. It cannot establish elaborated dependencies, kernel acceptance, axiom use or mathematical fidelity. We have not independently replayed that library. See the [Comparator scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md).

## Rights

This repository links to third-party works under their respective terms. No third-party manuscripts or source libraries are bundled. No additional reuse license is granted here.
