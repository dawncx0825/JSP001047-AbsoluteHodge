# Deligne's absolute Hodge conjecture

## Statements

* [ReadingSolution.lean](Bridge/ReadingSolution.lean) exposes `AbsoluteHodge.deligne` and `AbsoluteHodge.deligne_complex`.
* [Statement.lean](AbsoluteHodge/Statement.lean) fixes the ground field, variety and initial rational Betti vector. The condition `Hodge` tests membership in the untwisted filtration at p in degree 2p. This is filtration zero after the Tate twist. Rationality gives the conjugate condition.
* [GeometricDescent.lean](AbsoluteHodge/GeometricDescent.lean) defines `Paired`. The existential de Rham class precedes the universal embedding quantifier. For each embedding, the unique rational vector precedes the quantifiers over extensions to ℂ and over finite primes. One nonzero integer clears the denominators in every integral tower.
* [OpenComplexCase.lean](Bridge/OpenComplexCase.lean) uses `Y.baseChange (Sp.map σ.toAlgHom.toRingHom)` and the actual pullbacks on de Rham and étale cohomology. The formula for the twist uses the p-th power of the cyclotomic character in the fixed frame. Only uniqueness needs a single prime. [OpenComplexCaseModel](Bridge/OpenComplexCaseModel.lean) and [OpenComplexCaseTransfer](Bridge/OpenComplexCaseTransfer.lean) transfer the ground-field result to arbitrary smooth projective complex schemes.

## Last comparison

[ReadingEndpoint.lean](Bridge/ReadingEndpoint.lean) reduces the conclusion to `DeepWeights`. The arithmetic and geometric parts of the construction are described in [SpecializationComparison.md](Bridge/SpecializationComparison.md). Here is the final estimate in [ReadingFull.lean](Bridge/ReadingFull.lean).

Fix the marking, the vector and the weight index j ≤ −2. Put k = −j. Work on the vertical ray z = iy. The required bound concerns the square of the polarized length of the specialized vector multiplied by y^(k−1). All constants may depend on this fixed input.

1. [ReadingNormal](Bridge/ReadingNormal.lean) accounts for the single rational rescaling in the cycle test. [OpenDeepMark](Bridge/OpenDeepMark.lean) realizes the weight condition by a form α supported off the divisor and a family γ of primitives near intersections. The equations are valid locally along the relevant strata.
2. [OpenPoles](Bridge/OpenPoles.lean) constructs one logarithmic pole for each component. [OffReady](Bridge/OffReady.lean) supplies one cutoff profile valid for all components and all good lifts at the chosen height. Its transition lies between exponential radii. The logarithmic slope bound is C/y.
3. Differentiate the weighted primitive truncated before depth k. The face terms cancel by the equations on the intersections. [ReadingTruncation](Bridge/ReadingTruncation.lean) records this identity. [ReadingDecay](Bridge/ReadingDecay.lean) proves that for sufficiently small radii only the depth-k layer survives. [OffCorrection](Bridge/OffCorrection.lean) checks that the modification is exact after spreading and pulling back to the actual moving fiber. This step uses the vanishing of the primitive off the mask.
4. [CuspMetricLayer](Bridge/CuspMetricLayer.lean) changes the Kähler representative without changing its Betti class. Each term in the remaining layer has k differentiated cutoffs. Its squared energy is bounded in aggregate by the rank of the degree-zero harmonic space times K(C/y)^k. [CuspMetricMarked](Bridge/CuspMetricMarked.lean) compares this energy with the squared length for the fixed polarization. [ReadingVolume](Bridge/ReadingVolume.lean) bounds the harmonic rank by the common rank N.
5. The product is at most y^(k−1) B N K (C/y)^k = B N K C^k/y. The ray contains arbitrarily large admissible heights, so `absorb_power` gives the quantified estimate. The j = −1 case is handled earlier in [ReadingWeight](Bridge/ReadingWeight.lean).

## Review boundaries

The Lean argument uses a moving-family proof of the comparison step. The paper in the parent directory describes the mathematical reduction and cites external comparison results. Kernel replay concerns the formal statements and the definitions selected here. Semantic agreement with the prize statement and priority remain questions for review. Earlier progress notes in this repository describe intermediate targets and alternative routes.
