# Deligne's absolute Hodge conjecture in Lean

[Main theorems](Bridge/ReadingSolution.lean) · [Proof guide](Solution.md) · [Elaborated targets and axioms](evidence/period/SolutionAudit.log) · [Kernel replay](evidence/period/joint-kernel.log)

`AbsoluteHodge.deligne : JSP001047` proves the ground-field version. For every embedding the same rational Hodge class realizes the de Rham component and the entire finite tuple. `AbsoluteHodge.deligne_complex` gives the automorphism version for arbitrary smooth projective complex schemes and their conjugates.

## MathDB entry point

[Submission.lean](../Submission.lean) gives `Submission.solution` for MathDB 370916, with arbitrary codimension and all complex field automorphisms. The definition of [Absolute](Bridge/OpenComplexCase.lean) uses one rational class for the de Rham equality and all finite primes. `Submission.ground_field` gives the ground-field version. The entry point was compiled and [replayed separately](evidence/period/Submission.log) after checking the project chain. These are project statements supplied for review. The MathDB page does not currently offer a linked target for automatic verification.

## Verification

With Lean 4.34.1 both statements compiled and their axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The [joint check](reproduction/ReplayChain.lean) starts from the external imports at trust level zero and replays the [ordered project chain](reproduction/chain) into a common kernel environment. Its 1,650 modules include 1,637 project modules, an extracted prefix of Crew and 12 OAI modules importing project code transitively. It verifies that both endpoints are present as theorem declarations. As in LeanChecker, replay excludes partial and unsafe declarations.

The research build was incremental. It reused compiled libraries. The joint replay covers the project chain and assumes the other compiled imports. The [source manifest](reproduction/sources.tsv) records 10,834 files excluding mathlib and toolchain dependencies. The sources include 9,145 matching Git blobs from [OpenAI/math](https://github.com/openai/math) and [52 extracted, adapted or assembled modules](reproduction/ADAPTATIONS.md). The target, the comparison deductions and the new project code are described in the proof guide.

An extra check exposed an old compiled object that lacked the current `radial_scope` declaration. Six modules were recompiled from source in isolation and replayed before the joint check. See the [supplement](evidence/period/supplemental-mac.log), [Linux checks](evidence/period/comparison-linux.log) and [final incremental checks](evidence/period/weights-mac.log).

## Reproduction

The [source archive](dist/JSP001047-Lean-4.34.1.zip) includes the full input graph apart from mathlib and toolchain dependencies. Compare its [SHA256](dist/JSP001047-Lean-4.34.1.zip.sha256), unpack it and follow the [build instructions](reproduction/README.md) from the unpacked directory.

To assemble the same source tree from Git, use an OpenAI/math Git repository containing both revisions named in the manifest. From this directory run the following in a fresh location with enough space for the build.

```sh
python3 -B reproduction/stage.py "$OAI_REPO" "$STAGE"
cd "$STAGE"
python3 -B replicate.py --sources-only
lake exe cache get
lake env python3 -B replicate.py > build.log 2>&1
```

After either build, run the following from the unpacked or staged source directory, setting `REPO` to the absolute path of the repository root.

```sh
lake env bash -c 'export LEAN_PATH="$PWD/build:$LEAN_PATH" && bash "$1/check.sh"' check "$REPO"
```

[Build details](reproduction/README.md) give the clean build and replay procedures. A separate clean rebuild of every external dependency in the delivered package has not been run. Formal checks do not establish external acceptance, originality or prize priority.
