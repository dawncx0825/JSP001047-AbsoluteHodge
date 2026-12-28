module
public import Bridge.RankCover
public import Bridge.OrbitArithmetic

/-! Kill the reduction of the integral arithmetic system modulo four.
The same choice works on every later passage, including unpointed ones. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Isolate OrbitFrame OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.ArithmeticOrbits
attribute [local instance] binary
set_option maxHeartbeats 850000
variable {V : Hall} {I : Type} [Fintype I] [DecidableEq I]

private theorem four {x y : ℤ_[2]} (h : PadicInt.toZModPow 2 x = PadicInt.toZModPow 2 y) :
    ‖(x : ℚ_[2]) - (y : ℚ_[2])‖ ≤ 1/4 := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, _root_.zpow_neg, _root_.zpow_natCast] at h
  rw [← PadicInt.coe_sub]
  norm_num at h
  exact h

theorem level_pass {X : ArithmeticSystem 2 V I} (int : X.Integral) :
    ∃ (D : Hall) (f : Pass D V), f.Pointed ∧ Function.Injective D.a ∧
      ∀ (Z : Hall) (g : Pass Z D), LevelFour (dualGroup (Gamma X (f.comp g))) := by
  obtain ⟨u,hu⟩ := residue_labels.exists_residueLabel int.onAnchorZ 2
    ⟨_,rfl,int.continuous_onAnchorZ⟩ 1
  obtain ⟨D,f,hf,hinj,pin⟩ := pin_orbit u.M u.base
  have small (a : D.Anchor) (i j : I) : ‖((X.pull f).onAnchor a).val i j -
      (1 : Matrix I I ℚ_[2]) i j‖ ≤ 1/4 := by
    have e := congrArg u.label (pin a)
    rw [u.label_act,hu,mul_one] at e
    let M := int.onAnchorZ (pullAnchor f a)
    have h : PadicInt.toZModPow 2 (M.val i j) =
        PadicInt.toZModPow 2 ((1 : Matrix I I ℤ_[2]) i j) := by
      have h' := congrArg (fun x : GL I (ZMod (2^2)) => x.val i j) e
      change PadicInt.toZModPow 2 (M.val i j) = (1 : Matrix I I _) i j at h'
      rw [h',Matrix.one_apply,Matrix.one_apply]
      split <;> simp
    rw [← reach_onAnchorZ f int]
    change ‖(M.val i j : ℚ_[2]) - _‖ ≤ _
    convert four h using 3
    simp only [Matrix.one_apply]; split <;> simp
  refine ⟨D,f,hf,hinj,fun Z g => ?_⟩
  rw [PanelScreen.gamma_pass]
  rintro _ ⟨x,hx,rfl⟩ i j
  obtain ⟨p,hp⟩ := (Gamma (X.pull f) g).inv_mem hx
  change ‖(x⁻¹).val j i - (1 : Matrix I I ℚ_[2]) i j‖ ≤ _
  rw [← hp, ← reach_onAnchorZ g (int.pull f)]
  have eq : reach (int.pull f).onAnchorZ g p = (X.pull f).onAnchor (pullAnchor g p) :=
    (int.pull f).up_onAnchorZ _
  rw [eq,← Matrix.transpose_one (n := I) (α := ℚ_[2]),Matrix.transpose_apply]
  exact small _ _ _

#print axioms level_pass
end AbsoluteHodge.Bridge.RankTest
