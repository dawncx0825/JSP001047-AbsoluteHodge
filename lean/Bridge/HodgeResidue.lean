module
public import Bridge.HodgePackets
public import Bridge.HodgeDepth
public import Bridge.HodgeLocal

/-! Compare columns only to the precision paid by a packet.
The translate on the right uses the full rational contragredient action. -/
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

def moved (w : I → ℤ) (g : GL (Option I) Z₂) := g⁻¹.valᵀ * insertRow w

theorem moved_mod {m d : ℕ} (h : d ≤ m) {g u : GL (Option I) Z₂}
    (e : GeneralLinearGroup.map (PadicInt.toZModPow m) g =
      GeneralLinearGroup.map (PadicInt.toZModPow m) u) (w : I → ℤ) (i : Option I) :
    PadicInt.toZModPow d (moved w g i ()) = PadicInt.toZModPow d (moved w u i ()) := by
  let f := PadicInt.toZModPow (p := 2) m
  have eq : g⁻¹.val.map f = u⁻¹.val.map f := by
    change (GeneralLinearGroup.map f g⁻¹).val = (GeneralLinearGroup.map f u⁻¹).val
    rw [map_inv,map_inv,show GeneralLinearGroup.map f g = _ from e]
  have a : (moved w g).map f = (moved w u).map f := by
    rw [moved,moved,Matrix.map_mul,Matrix.map_mul]
    exact congrArg (fun x => xᵀ * (insertRow w).map f) eq
  rw [← PadicInt.zmod_cast_comp_toZModPow _ _ h]
  simp only [RingHom.comp_apply]
  exact congrArg _ (show f _ = f _ from congrFun (congrFun a i) ())

theorem moved_cast (w : I → ℤ) (g : GL (Option I) Z₂) (i : Option I) :
    (moved w g i () : ℚ_[2]) =
      ((contragredient _ (GeneralLinearGroup.map (algebraMap Z₂ ℚ_[2]) g)).val *ᵥ
        coords ℚ_[2] w) i := by
  let f := algebraMap Z₂ ℚ_[2]
  have eq : ((insertRow w).map f).col () = coords ℚ_[2] w := by
    ext j
    cases j <;> simp [Matrix.col,insertRow,coords,mark,f]
  change ((moved w g).map f) i () = (((GeneralLinearGroup.map f g)⁻¹).valᵀ *ᵥ _) i
  rw [moved,Matrix.map_mul,← map_inv,← eq]
  rfl

theorem inverse_unit {X : Panel 2 W I} {p : ℤ}
    (int : (rowPanel X p).toArithmeticSystem.Integral) (a : W.Anchor) :
    (int.onAnchorZ a)⁻¹.val *ᵥ Pi.single none 1 = Pi.single none 1 := by
  rw [← map_inv,mulVec_single_one]
  have e := rowSystem_unit X.toArithmeticSystem p a⁻¹
  rw [mulVec_single_one] at e
  have d := int.up_onAnchorZ a⁻¹
  funext i
  apply Subtype.ext
  have eq := congrFun (show (GeneralLinearGroup.map (algebraMap Z₂ ℚ_[2])
    (int.onAnchorZ a⁻¹)).val.col none = Pi.single none 1 from
      (congrArg (fun y : GL (Option I) ℚ_[2] => y.val.col none) d).trans e) i
  change ((int.onAnchorZ a⁻¹).val.col none i : ℚ_[2]) = (Pi.single none 1 : Option I → ℚ_[2]) i at eq
  rw [eq]
  cases i <;> simp

theorem home_arrow (C : LabelOperators S) (Y : C.Obj (Key (Option I) H))
    (w : I → ℤ) (g : ℕ → GL (Option I) Z₂)
    (fix : ∀ j, (g j)⁻¹.val *ᵥ Pi.single none 1 = Pi.single none 1)
    {m : ℕ → ℕ} (small : ∀ᶠ j in S.U, (H j).len ≤ m j)
    (e : ∀ j, GeneralLinearGroup.map (PadicInt.toZModPow (m j)) (g j) = 1)
    (h : C.Map (fun j => copP (H j) (insertRow w))
      (C.forward (fun j => copP (H j) (projOne I)) Y) Y) :
    C.Map (fun j => copP (H j) (insertRow w))
      (C.forward (fun j => copP (H j) (projOne I)) (C.run (fun j => relay (H j) (g j)) Y))
      (C.run (fun j => relay (H j) (g j)) Y) := by
  rw [scalarPart_relay C Y g fix,← C.back_le_iff,run_back,← C.back_comp]
  apply C.back_le_iff.mpr
  refine h.congr' ?_
  filter_upwards [small] with j hj
  rw [relay_symm,← copP_mul,copP_eq,copP_eq]
  apply congrArg cop
  ext i ⟨⟩
  have a := moved_mod hj ((e j).trans (map_one _).symm) w i
  rw [show moved w 1 = insertRow w by simp [moved]] at a
  exact a.symm

#print axioms moved_cast
#print axioms home_arrow
end AbsoluteHodge.Bridge.RankTest
