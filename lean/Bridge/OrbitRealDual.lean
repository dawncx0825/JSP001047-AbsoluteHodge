module
public import Bridge.OrbitRealMark
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-! The actual arithmetic system for the row argument:
one trivial summand and the dual of the Tate-twisted system.
Twisting changes arithmetic transport, but not rational Betti overlaps. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def renumber (X : ArithmeticSystem 2 W I) (e : I ≃ J) : ArithmeticSystem 2 W J where
  tr s t r := glReindex e (X.tr s t r)
  shift s t h := glReindex e (X.shift s t h)
  continuous_tr s t := (continuous_glReindex e).comp (X.continuous_tr s t)
  tr_trans _ _ _ _ _ := by rw [X.tr_trans,map_mul]
  tr_sail _ _ _ := by rw [X.tr_sail,map_one]
  tr_dock _ _ _ := by rw [X.tr_dock,map_glReindex]

theorem renumber_integral {X : ArithmeticSystem 2 W I} (h : X.Integral) (e : I ≃ J) :
    (renumber X e).Integral := by
  intro s t r
  obtain ⟨g,hg⟩ := h s t r
  exact ⟨glReindex e g,(map_glReindex ..).trans (congrArg (glReindex e) hg)⟩

def rowNumbers (I : Type) : Unit ⊕ (I × Unit) ≃ Option I where
  toFun
    | .inl _ => none
    | .inr i => some i.1
  invFun
    | none => .inl ()
    | some i => .inr (i,())
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

def rowSystem (X : ArithmeticSystem 2 W I) (p : ℤ) : ArithmeticSystem 2 W (Option I) :=
  renumber ((ArithmeticSystem.tate 2 W 0).sum (X.tensor (ArithmeticSystem.tate 2 W p)).dual)
    (rowNumbers I)

theorem rowSystem_integral {X : ArithmeticSystem 2 W I} (h : X.Integral) (p : ℤ) :
    (rowSystem X p).Integral := by
  have ht : (X.tensor (ArithmeticSystem.tate 2 W p)).Integral :=
    Tool.tensor.integral h ArithmeticSystem.powers_integral
  exact renumber_integral
    (Tool.sum.integral ArithmeticSystem.powers_integral (Tool.dual.integral ht ht)) _

theorem rowSystem_dual (X : ArithmeticSystem 2 W I) (p : ℤ) : DualBlock X (rowSystem X p) := by
  intro s t h
  constructor
  · intro j
    rfl
  intro i j
  change (X.shift s t h)⁻¹.val j i * ((1 : GL Unit ℚ)⁻¹).val () () = _
  simp

theorem rowSystem_unit (X : ArithmeticSystem 2 W I) (p : ℤ) (a : W.Anchor) :
    ((rowSystem X p).onAnchor a).val *ᵥ Pi.single none 1 = Pi.single none 1 := by
  funext j
  rw [mulVec,dotProduct_single,mul_one]
  cases j with
  | none =>
    change (scalarPadic Unit (W.chi 2 a ^ (0:ℤ))).val () () = _
    simp
  | some j =>
    rw [Pi.single_eq_of_ne (by simp)]
    rfl

end AbsoluteHodge.Bridge.Disk
