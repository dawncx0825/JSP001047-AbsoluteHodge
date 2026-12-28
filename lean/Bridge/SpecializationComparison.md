# Specialization at a connected affine source

[ReadingFinal](ReadingFinal.lean) proves `absolute_of_limit` with one intermediate hypothesis, `Kernel.LimitComparison`. The earlier [KernelEndpoint](KernelEndpoint.lean) uses two hypotheses. The arithmetic one has now been proved. The original question allows arbitrary marked varieties. The connected-source reduction precedes this step.

## The specialization kernel

[BundleGate](BundleGate.lean) and [BundleDecorated](BundleDecorated.lean) retain the auxiliary transverse section of the moving family. This is needed when applying [KernelRelative](KernelRelative.lean) to detect cohomology on nearby fibers. [KernelTunnel](KernelTunnel.lean) and [KernelTarget](KernelTarget.lean) compare those fibers with the chosen pencil. [KernelFinish](KernelFinish.lean) first proves injectivity at one point and then transports it over a sufficiently small sector. Its `remaining_zero` verifies the kernel bound after passing to the primitive quotient.

The two subsequent comparisons may use different points of this sector. The matrix of the actual specialization in the given markings is constant there. This is the reason that `combine` in [KernelEndpoint](KernelEndpoint.lean) can use both witnesses.

## Arithmetic at the center

[ReadingAction](ReadingAction.lean) realizes transport by an automorphism of the complex field as a gauge on the fixed field. [ReadingKummer](ReadingKummer.lean) fixes the direction of the cyclotomic character on the multiplicative group. [ReadingMatrix](ReadingMatrix.lean) uses [duality for gauges](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Geo/PD/SupportGauge.lean) and [ReadingCart](ReadingCart.lean) proves compatibility with the change of base. In dual bases, [ReadingPD](ReadingPD.lean) gives the identity

    Mᵀ N = χ(σ)⁻ᵈ I.

Here M acts on ordinary cohomology and N acts on compactly supported cohomology. The two equal twists cancel the multiplier when d = 2a, as proved in [ReadingTwist](ReadingTwist.lean).

[CornerScheme](CornerScheme.lean) realizes the topological excision square by algebraic pairs. [ReadingLift](ReadingLift.lean) reflects transport across the corresponding cohomology isomorphism. [ReadingEdge](ReadingEdge.lean) identifies the classes with the marked Poincaré dual coordinates. [ReadingMarked](ReadingMarked.lean), [CornerCentral](CornerCentral.lean) and [CornerCarries](CornerCarries.lean) then identify the two realizations on the literal central fiber. In particular, [ReadingCenter](ReadingCenter.lean) proves `central_arithmetic` for every automorphism fixing the base mark.

## Arithmetic on the tube

[DyadicExchange](DyadicExchange.lean) and [DyadicRat](DyadicRat.lean) compare transport through the tower with rational specialization. [DyadicTube](DyadicTube.lean) identifies its columns on the actual tube. [DyadicMatrix](DyadicMatrix.lean) packages them as a matrix. [DyadicFinal](DyadicFinal.lean) proves the full comparison and its projection. The quantification includes every compatible route and field automorphism. [KernelActions](KernelActions.lean) converts this to the sector statement used in [ReadingFinal](ReadingFinal.lean).

## Limit comparison

[ReadingEndpoint](ReadingEndpoint.lean) proves `absolute_of_deep`. [ReadingFull](ReadingFull.lean) discharges its hypothesis `DeepWeights` by a uniform power estimate. The implication to JSP001047 uses the connected-source reduction and the full arithmetic comparison.

[PathOrigin](PathOrigin.lean) and [ReadingNormal](ReadingNormal.lean) transport all columns by one common nonzero rational scalar. [ReadingOpen](ReadingOpen.lean) identifies the periods of a supported form on the actual moving fibers. [LefMatrix](LefMatrix.lean) makes the Lefschetz form constant in these markings. [ReadingUniform](ReadingUniform.lean) bounds the marked length and the error of approximation by a filtered class, uniformly over the good fibers. [ReadingVolume](ReadingVolume.lean) uses hard Lefschetz to bound the dimension of harmonic degree zero.

[OpenFinal](OpenFinal.lean) constructs a primitive with zero tangential restrictions on the boundary components. [OffFiber](OffFiber.lean) supplies adapted charts. [CuspSNCPrepared](CuspSNCPrepared.lean) makes the error small near the boundary, and [OffPole](OffPole.lean) proves the needed rate from the actual pencil. [ReadingHodgeLimit](ReadingHodgeLimit.lean) concludes `specialization_flags` at every mark satisfying the transport condition. [ReadingEquation](ReadingEquation.lean) uses a pole with a local holomorphic equation.

[ReadingWeight](ReadingWeight.lean) proves decay to zero for the whole step W(−1). For j ≤ −2, [ReadingDeep](ReadingDeep.lean) requires the squared length multiplied by y^(−j−1) to become arbitrarily small along arbitrarily large heights. Ordinary decay gives no such rate. [ReadingResolution](ReadingResolution.lean) explains where this bound enters the proof. See the [derivation](../Solution.md) of the required decay.

## Verification

The [Linux verification log](../evidence/period/comparison-linux.log) records the source hashes, commands, axiom reports and replays of the checked modules. [CheckResolved](../evidence/period/CheckResolved.lean) uses Lean's module setup file to resolve the imported artifacts and replays new constants with trust level zero. It uses existing upstream libraries. The checks cover the modules named in the log.

The [joint recheck](../evidence/period/joint-kernel.log) reaches both theorems in [ReadingSolution](ReadingSolution.lean). The [axiom audit](../evidence/period/SolutionAudit.log) displays the statements and the axiom reports.
