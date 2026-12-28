# JSP-001047 source replay

The two entry points in `src/Bridge/ReadingSolution.lean` are `AbsoluteHodge.deligne` over the ground field and `AbsoluteHodge.deligne_complex` on smooth projective complex schemes. Inspect `src/AbsoluteHodge/Statement.lean`, `src/AbsoluteHodge/GeometricDescent.lean` and `src/Bridge/OpenComplexCase.lean` for the definitions. The target uses a single rational class for de Rham and all finite places, with a uniform denominator.

## Independent reproduction

Use Python 3.10 or newer and Lean 4.34.1. Run in an unpacked source directory with sufficient memory and disk for a large mathlib build and the additional proof objects. No precompiled project files are included.

```sh
python3 -B replicate.py --sources-only
lake exe cache get
lake env python3 -B replicate.py > build.log 2>&1
```

The manifest locks mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612. An existing compatible mathlib-only LEAN_PATH also works without Lake. The driver checks all source hashes, builds in import order, and runs the kernel replay procedure separately on each module. It stops on error. For an interrupted build, repeat with `--resume` and the same mathlib environment. Raise `--memory` in MB for especially large modules. Full clean reproduction can take considerable time. The research run used incremental builds and reused previously checked imports.

The checker is adapted from LeanChecker at Lean commit 5045d0056413266e57c625dcd7c365b10e377c52. It replays the current module in an imported environment. Like LeanChecker, it omits unsafe and partial declarations. Audit.lean checks the public conclusions and their axioms separately.

## Provenance

The three tab-separated fields in sources.tsv are module name, SHA256, and origin. A Git revision refers to the matching file under lean/ in [OpenAI/math](https://github.com/openai/math). JSP001047 identifies project code. The remaining files are extractions, adaptations or comparison assemblies listed in ADAPTATIONS.md. See LICENSE for the Apache 2.0 license of the upstream code. OpenAI Codex developed the project proofs. This package does not assert external review, acceptance, priority or an award.

## Joint check of project declarations

After compilation a further check can replay the project in a single kernel environment. The list in `chain` includes all project modules and the 12 upstream modules depending on project modules. The command assumes mathlib is already on LEAN_PATH. It reads the compiled objects under build.

```sh
LEAN_PATH="$PWD/build:$LEAN_PATH" lean -j1 -M7400 -s65536 --run ReplayChain.lean chain
```

The script loads the other imports at trust level zero, then adds the project declarations by kernel replay in dependency order. It checks that both final declarations are theorems. The per-module checker is also useful for diagnosing missing imports as it exposes only that module's imports.
