module
public import Bridge.OrbitRealLines

/-! The notes on the landing section are actual integral Betti vectors,
transported from the gate marking. No chosen trivialization on the
punctured line is required. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems PeriodBounds.HodgeBounds

variable {W : Hall} {I : Type} [DecidableEq I] [Fintype I] {p : ℕ} [Fact p.Prime]
    {V : ArithmeticSystem p W I} (h : V.BettiIntegral)

def changeZ (x y : W.Mark) (e : W.loc x = W.loc y) : GL I ℤ := (h x y e).choose

theorem changeZ_up (x y : W.Mark) (e : W.loc x = W.loc y) :
    GeneralLinearGroup.map (algebraMap ℤ ℚ) (changeZ h x y e) = V.shift x y e :=
  (h x y e).choose_spec

theorem mapZ_injective : Function.Injective (GeneralLinearGroup.map (n := I) (algebraMap ℤ ℚ)) :=
  Units.map_injective (Matrix.map_injective (algebraMap ℤ ℚ).injective_int)

theorem changeZ_self (x : W.Mark) : changeZ h x x rfl = 1 := by
  apply mapZ_injective
  rw [changeZ_up,V.shift_rfl,map_one]

theorem changeZ_trans (x y z : W.Mark) (e : W.loc x = W.loc y) (d : W.loc y = W.loc z) :
    changeZ h x z (e.trans d) = changeZ h y z d * changeZ h x y e := by
  apply mapZ_injective
  rw [changeZ_up,map_mul,changeZ_up,changeZ_up,V.shift_trans]

theorem changeZ_dual (x y : W.Mark) (e : W.loc x = W.loc y)
    (hd : V.dual.BettiIntegral) : changeZ hd x y e = glDual (changeZ h x y e) := by
  apply mapZ_injective
  rw [changeZ_up,map_glDual,changeZ_up]
  rfl

theorem changeZ_local (x y : W.Mark) (e : W.loc x = W.loc y) :
    ∀ᶠ a : W.Mark × W.Mark in 𝓝 (x,y),
      ∀ d, changeZ h a.1 a.2 d = changeZ h x y e := by
  filter_upwards [shift_local V x y e] with a ha d
  apply mapZ_injective
  rw [changeZ_up,changeZ_up,ha d]

theorem changeZ_mul (x y : W.Mark) (e : W.loc x = W.loc y) (v : I → ℤ) :
    (fun i => ((changeZ h x y e).val.mulVec v i : ℚ)) =
      (V.shift x y e).val *ᵥ (fun i => (v i : ℚ)) := by
  rw [← changeZ_up h]
  exact funext ((algebraMap ℤ ℚ).map_mulVec _ _)

section Bell
variable (C : Cage W) {A : ArithmeticSystem p C.W I} (hi : A.BettiIntegral)
    (S : Set (I → ℤ))

local notation "P" => markedLines C

open Classical in
def noteAt (v : S) (y : (P).Y) : I → ℤ :=
  if hy : y ∈ (P).landing then
    (changeZ hi _ _ (aux_loc C hy)).val *ᵥ v.val
  else 0

theorem noteAt_eq (v : S) {y : (P).Y} (hy : y ∈ (P).landing) :
    noteAt C hi S v y = (changeZ hi _ _ (aux_loc C hy)).val *ᵥ v.val := by
  rw [noteAt,dite_eq_left hy]

def lineBell : Bell (P) I where
  Name := S
  note := noteAt C hi S
  local_note v y hy := by
    have hn : Continuous (fun z : (P).Y => (C.gate.lift ((P).base z),above C z)) :=
      (C.gate.lift.continuous.comp (P).continuous_base).prodMk (above_cont C)
    filter_upwards [hn.continuousAt (x := y) (changeZ_local hi _ _ (aux_loc C hy))] with z hz hl
    rw [noteAt_eq C hi S _ hl,noteAt_eq C hi S _ hy,hz (aux_loc C hl)]

theorem note_move (v : S) (x y : (P).Y) (e : (P).co x = (P).co y)
    (hx : x ∈ (P).landing) :
    (lineBell C hi S).note v y = (changeZ hi _ _ (overlap C e)).val *ᵥ
      (lineBell C hi S).note v x := by
  have hb : (P).base x = (P).base y := congrArg Prod.fst e
  have hy : y ∈ (P).landing := (congrArg Prod.snd e).symm.trans
    (hx.trans (congrArg (P).aux hb))
  change noteAt C hi S v y = _ *ᵥ noteAt C hi S v x
  rw [noteAt_eq C hi S _ hy,noteAt_eq C hi S _ hx,mulVec_mulVec,← Units.val_mul,
    ← changeZ_trans]
  have he (a b : C.W.Mark) (ea : C.W.loc a = C.W.loc (above C y))
      (eb : C.W.loc b = C.W.loc (above C y)) (h : a = b) :
      changeZ hi a _ ea = changeZ hi b _ eb := by subst b;rfl
  rw [he _ _ (aux_loc C hy) ((aux_loc C hx).trans (overlap C e)) (congrArg C.gate.lift hb.symm)]
end Bell
end AbsoluteHodge.Bridge.Disk
