module
public import Bridge.CuspProjectiveWeight
public import Bridge.CuspLogPole

/-! A projective hyperplane gives an actual logarithmic pole, with
the same smooth curvature for every choice of coordinate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Hyperplane
open AlgebraicGeometry PSpace OAI.NumberTheory.Transcendence Analytic Form
open TopologicalSpace (Opens)
set_option maxHeartbeats 2200000
variable {ι : Type} [Fintype ι]

theorem nz (i : ι) (x : CP ι) (h : x ∈ patch i) : (weight i x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (weight_pos h).ne'

def form (i : ι) := logCurv (fun x => (weight i x : ℂ)) (patch_smooth i) (nz i)

theorem agree (i j : ι) :
    restr (show patch i ⊓ patch j ≤ patch i from inf_le_left) (form i) =
    restr (show patch i ⊓ patch j ≤ patch j from inf_le_right) (form j) := by
  rw [form,form,logCurv_restr,logCurv_restr]
  refine logCurv_transition _ _ _ _ (z := fun x => normVec j x i) ?_ ?_ ?_
  · exact fun _ h => (CP.regAt_normVec h.2).apply i
  · exact fun _ h => ((InChart.rep h.2).inChart_iff.mp h.1).ne_zero
  · exact fun _ h => complex_weight i h.2

theorem curvature :
    ∃ Ω : Form (CP ι), Ω.HasDeg 2 ∧
      ∀ i : ι, restr (show patch i ≤ ⊤ from le_top) Ω = form i := by
  obtain ⟨a,ha⟩ := gluing_restr (ι := ι) (X := CP ι) (U := ⊤) (V := patch) form (fun _ => le_top)
    (fun x _ => exists_inChart x) agree
  refine ⟨proj 2 a,hasDeg_proj _ _,fun i => ?_⟩
  rw [← proj_restr,ha]
  exact (logCurv_deg (patch_smooth i) (nz i)).proj_self

def pole (i : ι) : LogPole (CP ι) :=
  ⟨weight i,smooth i,weight_nonneg i,patch i,fun _ => weight_iff.symm,
    curvature.choose,curvature.choose_spec.1,curvature.choose_spec.2 i⟩

#print axioms curvature
#print axioms pole
end AbsoluteHodge.Bridge.Disk.Shore.Hyperplane
