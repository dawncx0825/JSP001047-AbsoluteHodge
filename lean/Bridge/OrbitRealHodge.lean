module
public import Bridge.OrbitRealPanel
public import Bridge.IsolateCert

/-! The prescribed class, evaluated on the dual of its Tate twist,
annihilates F¹. The added unit coordinate contributes zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open Isolate OrbitFrame

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I]

theorem tensor_tate_mem {X : MHS I} {p : ℤ} {v : I → ℂ}
    (h : v ∈ X.F p) :
    vecTensor v (1 : Unit → ℂ) ∈ (X.tens (MHS.step Unit (-p))).F 0 := by
  have hz : (1 : Unit → ℂ) ∈ (MHS.step Unit (-p)).F (-p) := by
    simp [MHS.step_F,stepF]
  have hs := apply_mem_convSub (A := X.F) (B := (MHS.step Unit (-p)).F) vecTensor h hz
  rwa [MHS.tens_F,← add_neg_cancel p]

theorem rowPanel_hodge {X : Panel 2 W I} {p : ℤ} {s : W.Mark} {w : I → ℤ}
    (h : (fun i => (w i : ℂ)) ∈ (X.fiber s).F p) :
    ∀ x ∈ ((rowPanel X p).fiber s).F 1, (fun a => (mark w a : ℂ)) ⬝ᵥ x = 0 := by
  intro x hx
  have hx' := renumber_F.mp hx
  change x ∘ rowNumbers I ∈ ((MHS.step Unit (-0)).sum
    ((X.fiber s).tens (MHS.step Unit (-p))).dual).F 1 at hx'
  rw [MHS.sum_F,mem_sumSub,MHS.step_F,MHS.dual_F,sub_self] at hx'
  have hz : x none = 0 := by
    have e := hx'.1
    simp only [stepF,neg_zero,not_le.mpr zero_lt_one,ite_false,Submodule.mem_bot] at e
    exact congrFun e ()
  have he := mem_dotPerp.mp hx'.2 _ (tensor_tate_mem h)
  rw [dotProduct_comm]
  simp only [dotProduct,Fintype.sum_option,hz,zero_mul,zero_add,mark]
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_unique,
    vecTensor_apply,Pi.one_apply,mul_one] at he
  exact he

omit [Fintype I] [DecidableEq I] in
theorem hodge_cleared {u : I → ℚ} {w : I → ℤ} {d : ℚ}
    (hd : Clears u w d) {L : Submodule ℂ (I → ℂ)}
    (h : (fun i => (u i : ℂ)) ∈ L) : (fun i => (w i : ℂ)) ∈ L := by
  have e : (fun i => (w i : ℂ)) = (d : ℂ) • fun i => (u i : ℂ) := by
    funext i
    simpa only [Rat.cast_intCast,Rat.cast_mul,Pi.smul_apply,smul_eq_mul] using
      congrArg (fun r : ℚ => (r : ℂ)) (hd.2 i)
  rw [e]
  exact L.smul_mem _ h

end AbsoluteHodge.Bridge.Disk
