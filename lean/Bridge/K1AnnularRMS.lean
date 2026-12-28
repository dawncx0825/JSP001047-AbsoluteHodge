module
public import Bridge.K1RootTangent
public import Bridge.K1CallDistance

/-! The distance conclusion H13 from the two scalar bounds H12. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice MeasureTheory
open scoped OAI.Analysis.Harmonic
attribute [local instance] gate_primed
variable {F : ThermalInput} {X : Safe F.C.mood} {D : Console F X}
    {b : PairedAnnuli} (v : D.Valid b)

def callBound (μ : Measure Circle) : Prop :=
  ∀ (r : Bool) (s : ℝ), 0 ≤ s →
    call (v.root r) (v.root (!r)) (b.h * s + (1-b.h) * b.slip D.A) ≤
      b.h * ∫ z, call (v.phase (fun _ => z) r) (v.phase (fun _ => z) (!r)) s ∂μ

theorem annular_rms (aim : D.Aimed b) {μ : Measure Circle} [IsFiniteMeasure μ]
    (cont : ∀ r, Continuous (fun z => v.phase (fun _ => z) r))
    (h : callBound v μ) :
    D.dtan ≤ Real.sqrt (∫ z, dist (v.phase (fun _ => z) false)
      (v.phase (fun _ => z) true)^2 ∂μ) + b.loss D.A := by
  let p r := fun z => v.phase (fun _ => z) r
  have hc (r) : Continuous (p r) := cont r
  have hm : Continuous (fun z : Circle × ℝ => bothCalls (p false z.1) (p true z.1) z.2) := by
    unfold bothCalls
    fun_prop
  have hi (r : Bool) (s : ℝ) :
      Integrable (fun z => call (p r z) (p (!r) z) s) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have fin : Integrable (fun z => dist (p false z) (p true z)^2) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have step := averaged_distance (v.root false) (v.root true) (p false) (p true) b.h_pos
    (mul_nonneg (sub_nonneg.mpr b.h_lt.le) (b.slip_nonneg (v.polished false).nonneg))
    hm.aestronglyMeasurable fin
  have lower := root_tangent v aim
  apply (mul_le_mul_iff_right₀ b.h_pos).mp
  rw [mul_add,PairedAnnuli.loss,← mul_div_assoc,mul_comm b.h ((1-b.h) * _),mul_div_cancel_right₀ _ b.h_pos.ne']
  apply lower.trans
  apply step
  intro s hs
  unfold bothCalls
  erw [integral_add (hi false s) (hi true s)]
  rw [mul_add]
  exact add_le_add (h false s hs) (h true s hs)

#print axioms annular_rms
end AbsoluteHodge.Bridge.K1
