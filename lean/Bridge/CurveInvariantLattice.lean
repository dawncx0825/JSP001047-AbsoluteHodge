module
public import Bridge.CurveInvariantBound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PerfectDual

/-! The orbit under homeomorphisms of a rational Betti vector is finite
when a common positive pairing is constant on the orbit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate Sing
variable {S : Type} [TopologicalSpace S]

abbrev complexBetti (v : Betti S ℚ) : Betti S ℂ :=
  bCoeff S (algebraMap ℚ ℂ).toAddMonoidHom v

theorem complexBetti_injective (h : Sing.FiniteType S) :
    Function.Injective (complexBetti (S := S)) := by
  have := h.homology
  intro x y he
  apply (bEval_bijective_of_rat S ℚ).injective
  apply (DG.dualOver.toAll (Ch S).H ℤ ℚ ℚ).injective
  ext z
  have hz := congrArg (fun w => bEval S ℂ w z) he
  dsimp only [complexBetti] at hz
  rw [bEval_bCoeff,bEval_bCoeff] at hz
  exact (algebraMap ℚ ℂ).injective hz

theorem betti_real_tower (h : Sing.FiniteType S) : IsScalarTower ℝ ℂ (Betti S ℂ) := by
  have := h.homology
  constructor
  intro a b x
  let e := DG.dualOver.toAll (Ch S).H ℤ ℂ ℂ
  apply (bEval_bijective_of_rat S ℂ).injective
  apply e.injective
  rw [bEval_linear S ℂ ℂ, bEval_linear S ℂ ℝ, bEval_linear S ℂ ℂ]
  change (a • b) • e (bEval S ℂ x) = a • b • e (bEval S ℂ x)
  exact smul_assoc _ _ _

theorem finite_lattice_orbit (h : Sing.FiniteType S) {I : Type}
    (v : Betti S ℚ) (w : I → Betti S ℚ)
    (hw : ∀ i, ∃ e : S ≃ₜ S, w i = bPull e.continuous ℚ v)
    (Q : Betti S ℂ →ₗ[ℂ] Betti S ℂ →ₗ[ℂ] ℂ)
    (hq : ∀ x ∈ Submodule.span ℝ (Set.range fun i => complexBetti (w i)),
      x ≠ 0 → 0 < (Q x x).re)
    (he : ∀ i, Q (complexBetti (w i)) (complexBetti (w i)) =
      Q (complexBetti v) (complexBetti v)) :
    (Set.range w).Finite := by
  have := h.homology
  have := h.finite_self ℂ
  have := betti_real_tower h
  have : Module.Finite ℝ (Betti S ℂ) := Module.Finite.trans ℂ _
  let U := Submodule.span ℝ (Set.range fun i => complexBetti (w i))
  let e := DG.dualOver.toAll (Ch S).H ℤ ℂ ℂ
  let P := ((e.toLinearMap ∘ₗ (bEval_linear S ℂ ℂ).map).restrictScalars ℝ) ∘ₗ U.subtype
  have hp : Function.Injective P :=
    (e.injective.comp (bEval_bijective_of_rat S ℂ).injective).comp Subtype.val_injective
  let q := (Q.restrictScalars₁₂ ℝ ℝ).compl₁₂ U.subtype U.subtype
  have hq' (x : U) (hx : x ≠ 0) : 0 < (q x x).re :=
    hq x x.property (fun h => hx (Subtype.ext h))
  obtain ⟨d,hd,hφ⟩ := finite_period_denominator
    (DG.dualOver.toAll (Ch S).H ℤ ℚ ℚ (bEval S ℚ v))
  have hf := finite_positive_period_level q hq' P hp (Q (complexBetti v) (complexBetti v)).re d hd
  apply Set.Finite.of_finite_image (f := complexBetti) _ (complexBetti_injective h).injOn
  apply (hf.image Subtype.val).subset
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  refine ⟨⟨_,Submodule.subset_span (Set.mem_range_self (f := fun i => complexBetti (w i)) i)⟩,
    ⟨congrArg Complex.re (he i),?_⟩,rfl⟩
  intro z
  change ∃ a : ℤ, (a:ℂ) = d * bEval S ℂ (complexBetti (w i)) z
  obtain ⟨f,hf⟩ := hw i
  rw [complexBetti, bEval_bCoeff,hf,bEval_bPull]
  exact hφ _

end AbsoluteHodge.Bridge
