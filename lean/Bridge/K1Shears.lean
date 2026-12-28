module
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TerminalShears
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Shear
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.SignDiamond

/-! A bounded elementary shear acts trivially on a family of bands
when its source is Maxwell and lies below its target. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open Filter LimitStates Matrix FlagInterpolation OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
variable [Digit] [FullBandLaws] {α I : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

theorem bounded_shear [Fintype I] [DecidableEq I]
    (a : I → ComplexBand B t Unit) {i j : I} (hne : i ≠ j)
    (hx : (a i).Maxwell) (le : a i ≤ a j)
    (p : α → ℂ) (R : ℝ) (hp : ∀ᶠ u in B.U, ‖p u‖ ≤ R) :
    (FullBand.cfamily a).wire (fun u => 1 + single j i (p u)) = FullBand.cfamily a := by
  have eq : matrixGerm B.U (fun u => (1 : Matrix I I ℂ) + single j i (p u)) =
      Matrix.transvection j i (seqGerm B.U p) := by
    rw [matrixGerm_add,matrixGerm_one,Matrix.transvection]
    congr 1
    ext x y
    by_cases h : j = x ∧ i = y <;> simp [matrixGerm, single_apply, h]; rfl
  have unit : IsUnit (matrixGerm B.U (fun u => (1 : Matrix I I ℂ) + single j i (p u))) := by
    rw [eq]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transvection_of_ne _ _ hne.symm]; exact isUnit_one
  rw [← jack_flicker unit,eq]
  refine jack_tv_cfamily a hne _ fun nz => ?_
  have n : ∀ᶠ u in B.U, p u ≠ 0 := Ultrafilter.eventually_not.mpr fun e => nz (Germ.coe_eq.mpr e)
  rw [pin_fleck nz]
  exact (hx.wire_scalar_le p n (B.eval_log_nonpos R hp)).trans le

variable {a b : ComplexBand B t Unit}

lemma fixed_direct (h : a.Maxwell) {p} (bounded : Coincidence.Bounded B.U p) :
    a.graph a p = a.twins a := by
  obtain ⟨R,hR⟩ := bounded
  simp only [FullBand.graph, Vec.upper_single, FullBand.twins]
  exact bounded_shear (pick a a) (by decide : true ≠ false) h le_rfl p R hR

lemma fixed_lower_direct (h : a.Maxwell) (le : a ≤ b) (z : ℂ) :
    (a.twins b).wire (fun _ => lower z) = a.twins b := by
  simp only [Vec.lower_single, FullBand.twins]
  exact bounded_shear (pick a b) (by decide : false ≠ true) h le (fun _ => z) ‖z‖
    (.of_forall fun _ => le_rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
