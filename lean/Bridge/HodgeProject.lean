module
public import Bridge.RankReadings
public import Bridge.RankPure
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.MarkEstimates

/-! Recover the scalar register from the distinguished summand.
This uses only a single Hodge screen for the fine test. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter Isolate OrbitFrame Disk
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet Topology
attribute [local instance] binary arena_laws
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
local notation "Z₂" => ℤ_[2]
local notation "Key" => InsertionMatch.Key
variable {I : Type} [Fintype I] [DecidableEq I] {W : Hall}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H]

def projOne (I : Type) : Matrix Unit (Option I) Z₂ :=
  of fun _ i => if i.isSome then 0 else 1

def insertRow (w : I → ℤ) : Matrix (Option I) Unit Z₂ :=
  of fun i _ => (mark w i : Z₂)

omit [DecidableEq I] in
theorem retract_row (w : I → ℤ) : projOne I * insertRow w = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [mul_apply,Fintype.sum_option,projOne,insertRow,mark]

def scalarPart (H : ℕ → Region) [S.Brief H] (t : Table S (fun _ : Unit => Option I)) :=
  t.C.forward (fun i => copP (H i) (projOne I)) (t.read () H)

theorem scalarPart_relay (C : LabelOperators S)
    (Y : C.Obj (Key (Option I) H)) (g : ℕ → GL (Option I) Z₂)
    (fix : ∀ j, (g j)⁻¹.val *ᵥ Pi.single none 1 = Pi.single none 1) :
    C.forward (fun j => copP (H j) (projOne I)) (C.run (fun j => relay (H j) (g j)) Y) =
    C.forward (fun j => copP (H j) (projOne I)) Y := by
  let r := fun j => relay (H j) (g j)
  have e (j) : (copP (H j) (projOne I)).comp (r j).symm.toAddMonoidHom =
      copP (H j) (projOne I) := by
    unfold r
    rw [relay_symm,← copP_mul]
    apply congrArg (copP (H j))
    ext ⟨⟩ i
    have a := fix j
    rw [mulVec_single_one] at a
    have d := congrFun a i
    cases i <;> simpa [Matrix.col,Pi.single_apply,projOne,mul_apply,Fintype.sum_option] using d
  rw [LabelOperators.run_eq_forward,← C.forward_comp]
  congr 1
  funext j
  exact AddMonoidHom.ext fun x => by
    have h := DFunLike.congr_fun (e j) (r j x)
    simpa [AddMonoidHom.comp_apply] using h.symm

def scalarTest (S : Scale ℕ) (H : ℕ → Region) [S.Brief H] (w : I → ℤ) :=
  query (S := S) (scalarPart H) (fun t => t.read () H) (fun _ => insertRow w)

omit [DecidableEq I] in
theorem scalarTest_ok {l r : ℝ} (box : S.Box H l r) (w : I → ℤ) (b : Bool) :
    Measurement (scalarTest S H w b) :=
  query_ok _ _ _ (.forward _ (.base (.read () box)) (.base (.hot (Few.tag S Unit _))))
    (.base (.read () box)) b

theorem cold_projection (C : LabelOperators S)
    {L : ℕ → Region} [S.Brief L] (Y : C.Obj (Key (Option I) H))
    (cold : C.forward (fun j => fall _ (H j) (L j)) Y = ⊥) :
    C.forward (fun j => fall _ (H j) (L j))
      (C.forward (fun j => copP (H j) (projOne I)) Y) = ⊥ := by
  have sur : ∀ᶠ j in S.U, Function.Surjective (copP (L j) (projOne I)) := by
    refine .of_forall fun j x => ⟨copP (L j) (insertRow (0 : I → ℤ)) x,?_⟩
    have e := copP_mul (L j) (projOne I) (insertRow (0 : I → ℤ))
    rw [retract_row,copP_one] at e
    exact DFunLike.congr_fun e.symm x
  rw [← C.forward_bot_surjective sur,← cold,← C.forward_comp,← C.forward_comp]
  congr 1
  exact funext fun _ => AddMonoidHom.ext fun _ => fall_opP ..

#print axioms scalarPart_relay
#print axioms cold_projection
end AbsoluteHodge.Bridge.RankTest
