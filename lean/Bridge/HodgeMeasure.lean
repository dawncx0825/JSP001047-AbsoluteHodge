module
public import Bridge.HodgeResidue

/-! The only numerical queries for the fine direction are the two
sizes defining scalarTest on one symmetric band. -/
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

variable [FullBand.Nesting] {X : Panel 2 W I} {p : ℤ} {w : I → ℤ}
    {b : ℕ → MarkedOrbitBranch W (Option (Fin 1))}
    (int : (rowPanel X p).toArithmeticSystem.Integral)
local notation "R" => PanelScreen.screen int 0

theorem read_packet (sound : (rowPanel X p).Sound) (fit : (R).Fits N)
    (hw : (fun j => (w j : ℂ)) ∈ (X.fiber W.zero).F p)
    {s : ℕ → ℕ} [S.Brief (middle s)] [S.Brief (firstHalf s)] {r : ℝ}
    (digit : S.AtDigit (fun j => s j) r) (hr : 0 < r)
    {m : ℕ → ℕ} (small : ∀ᶠ j in S.U, (middle s j).len ≤ m j)
    (G : ℕ → GL (Option I) Z₂)
    (a : Answer S K N (fun j => (b j).leaf))
    (acc : ∀ i, Accurate K (fun j => (b j).plays (a.pick i j)))
    (base : ∀ j, GeneralLinearGroup.map (PadicInt.toZModPow (m j))
      (int.onAnchorZ ((b j).jump (a.pick none j))) = 1)
    (jump : ∀ j, GeneralLinearGroup.map (PadicInt.toZModPow (m j))
      (int.onAnchorZ ((b j).jump (a.pick (some 0) j))) =
      GeneralLinearGroup.map (PadicInt.toZModPow (m j)) (G j))
    (standard : Standard ((a.tint (some 0)).L.state ((R).score S b (a.pick (some 0))).diag))
    (agree : ∀ d, scalarTest S (middle s) w d
        ((a.tint none).table (fun _ : Unit => (R).score S b (a.pick none))) =
      scalarTest S (middle s) w d
        ((a.tint (some 0)).table (fun _ : Unit => (R).score S b (a.pick (some 0))))) :
    TwoArrows (coords ℚ_[2] w)
      (fun j => contragredient _ (GeneralLinearGroup.map (algebraMap Z₂ ℚ_[2]) (G j))) s := by
  let H := middle s
  let L := firstHalf s
  let y := fun i => (R).score S b (a.pick i)
  let Y := fun t : Table S (fun _ : Unit => Option I) => t.read () H
  let t := fun i => (a.tint i).table (fun _ : Unit => y i)
  let A := fun i => (a.tint i).obj H (y i).pack
  have fix (i) (j : ℕ) : ((y i).g j)⁻¹.val *ᵥ Pi.single none 1 = Pi.single none 1 :=
    inverse_unit int _
  have loc (i) := local_arrow (H := H) int (a.pick i) sound fit hw (acc i) (a.tint i)
  have eq (i) : scalarPart H (t i) =
      (a.tint i).C.forward (fun j => copP (H j) (projOne I)) (A i) :=
    scalarPart_relay _ _ _ (fix i)
  have prof : Standard ((a.tint (some 0)).L.state (y (some 0)).pack) := by
    dsimp [y]
    rw [diagonal_score]
    exact standard
  obtain ⟨cold,hot⟩ := extremal (a.tint (some 0)) (y (some 0)).pack digit prof
  have room : 0 < S.span (Key Unit L) := by
    have e : S.span (Key Unit L) = _ := (three_boxes digit).2.1.span_all (Unit × Bool)
    rw [e,zero_sub,neg_neg]
    exact mul_pos (by exact_mod_cast Nat.card_pos) hr
  have changeL : (fun j => (L j).len) = s := funext fun j => (halves s j).2.1
  refine changeL ▸ twoArrows_of_queries (K := H) (L := L) (scalarPart H) Y
    (fun _ => insertRow w) (t none) (t (some 0)) (A (some 0)) (y (some 0)).g rfl
    (fun j => (halves s j).1) room ?_ hot (coords ℚ_[2] w)
    (fun j => contragredient _ (GeneralLinearGroup.map (algebraMap Z₂ ℚ_[2]) (G j)))
    (fun j => moved w (G j)) ?_ (fun j => moved_cast w (G j)) ?_ ?_ ?_ agree
  · rw [eq]; exact cold_projection _ _ cold
  · intro j i
    cases i <;> simp [insertRow,coords,mark]
  · exact small.mono fun j hj => moved_mod hj (jump j) w
  · exact home_arrow _ _ _ _ (fix none) small base (loc none)
  · rw [eq]; exact loc _

#print axioms read_packet
end AbsoluteHodge.Bridge.RankTest
