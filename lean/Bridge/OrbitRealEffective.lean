module
public import Bridge.OrbitRealGeometric
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! Move a non-effective panel into the effective range without changing
the arithmetic orbit estimates. This is a single Tate twist of the
whole panel, including its distinguished trivial summand. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Isolate OAI.NumberTheory.Transcendence Groups MumfordTate.Spec PeriodBounds.MarkedSystems

variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {X : Panel 2 W I}

def raised (X : Panel 2 W I) (p : ℤ) : Panel 2 W I :=
  renumberPanel (X.tensor (Panel.tate 2 W (-p))) (Equiv.prodUnique I Unit)

theorem raised_integral (h : X.toArithmeticSystem.Integral) (p : ℤ) :
    (raised X p).toArithmeticSystem.Integral := by
  have ht : (X.toArithmeticSystem.tensor (ArithmeticSystem.tate 2 W (-p))).Integral :=
    Tool.tensor.integral h ArithmeticSystem.powers_integral
  exact renumber_integral ht (Equiv.prodUnique I Unit)

theorem raised_sound [HorizontalClosure] (h : X.Sound) (p : ℤ) : (raised X p).Sound := by
  have ht : (X.tensor (Panel.tate 2 W (-p))).Sound := h.tensor (Panel.Sound.powers 2 W Unit (-p))
  exact Panel.Sound.mono _ (renumber_mono _ (Equiv.prodUnique I Unit)) ht

theorem raised_effective {s : W.Mark} {p : ℤ} (h : (X.fiber s).F (-p) = ⊤) :
    ((raised X p).fiber s).F 0 = ⊤ := by
  refine eq_top_iff.mpr (fun v _ => ?_)
  rw [raised,renumber_F]
  change v ∘ (Equiv.prodUnique I Unit) ∈ ((X.fiber s).tens (MHS.step Unit (-(-p)))).F 0
  rw [tensor_tate_iff,add_zero,h]
  exact trivial

theorem raised_twist (int : X.toArithmeticSystem.Integral) (p : ℤ) :
    UnitTwist (raised_integral int p).onAnchorZ int.onAnchorZ := by
  intro a
  let χ := W.chi 2 a ^ (-p)
  let ι := algebraMap ℤ_[2] ℚ_[2]
  have hmul : ι χ⁻¹.val * ι χ.val = 1 := by rw [← map_mul,Units.inv_mul,map_one]
  refine ⟨ι χ⁻¹.val,le_antisymm (PadicInt.norm_le_one _) ?_,?_⟩
  · calc
      1 = ‖ι χ⁻¹.val * ι χ.val‖ := by rw [hmul,norm_one]
      _ = ‖ι χ⁻¹.val‖ * ‖ι χ.val‖ := norm_mul _ _
      _ ≤ ‖ι χ⁻¹.val‖ := mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  · rw [rationalAction,rationalAction,int.up_onAnchorZ,(raised_integral int p).up_onAnchorZ]
    ext i j
    change (X.onAnchor a).val i j =
      ι χ⁻¹.val * ((X.onAnchor a).val i j * (scalarPadic Unit χ).val () ())
    rw [scalarPadic_val,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one]
    change _ = _ * (_ * ι χ.val)
    rw [mul_left_comm,hmul,mul_one]

end AbsoluteHodge.Bridge.Disk
