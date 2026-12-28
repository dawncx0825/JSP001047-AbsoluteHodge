module
public import Bridge.HodgeProject

/-! The simultaneous Hodge profile supplies both extremal subbands.
The high and low registers are identified by their lengths. -/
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

def middle (s : ℕ → ℕ) (j : ℕ) : Region := ⟨-(s j:ℤ),s j,by omega⟩
def firstHalf (s : ℕ → ℕ) (j : ℕ) : Region := ⟨-(s j:ℤ),0,by omega⟩
def lastHalf (s : ℕ → ℕ) (j : ℕ) : Region := ⟨0,s j,by omega⟩

theorem halves (s : ℕ → ℕ) (j) :
    (middle s j).len = (firstHalf s j).len + (firstHalf s j).len ∧
    (firstHalf s j).len = s j ∧ (lastHalf s j).len = s j := by
  simp [Region.len,firstHalf,lastHalf,middle];omega

variable {s : ℕ → ℕ} {r : ℝ}

theorem three_boxes (h : S.AtDigit (fun j => s j) r) :
    S.Box (middle s) (-r) r ∧ S.Box (firstHalf s) (-r) 0 ∧ S.Box (lastHalf s) 0 r := by
  have hz : S.AtDigit (fun _ => 0) 0 := by simp [OAI.Analysis.Scale.AtDigit]
  have hn : S.AtDigit (fun j => -(s j : ℤ)) (-r) := by simpa using hz.sub h
  exact ⟨⟨hn,h⟩,⟨hn,hz⟩,hz,h⟩

theorem width_change {L R : ℕ → Region} [S.Brief L] [S.Brief R] (C : LabelOperators S)
    (Y : C.Obj (Key I H)) (eq : ∀ j, (L j).len = (R j).len)
    (le : ∀ j, (R j).len ≤ (H j).len)
    (hot : C.back (fun j => rise _ (R j) (H j)) Y = ⊤) :
    C.back (fun j => rise _ (L j) (H j)) Y = ⊤ := by
  have inj (j) : Function.Injective (rise (I × Bool) (L j) (R j)) := by
    refine Function.LeftInverse.injective (g := rise _ (R j) (L j)) ?_
    intro x
    funext i
    change wordUp _ _ (wordUp _ _ (x i)) = x i
    rw [wordUp_eq (eq j).ge,wordUp_eq (eq j).le,DigitRing.high_comp,DigitRing.high_self]
  rw [← C.back_top_injective (Eventually.of_forall inj),← hot,← C.back_comp]
  congr 1
  refine funext fun j => AddMonoidHom.ext fun x => funext fun i => ?_
  change wordUp (L j) (H j) (x i) =
    wordUp (R j) (H j) (wordUp (L j) (R j) (x i))
  rw [wordUp_eq ((eq j).le.trans (le j)),wordUp_eq (le j),wordUp_eq (eq j).le,
    DigitRing.high_comp]

variable [FullBand.Nesting] [S.Brief (middle s)] [S.Brief (firstHalf s)]

theorem extremal (t : Tint S K N) (X : Pack S.U I)
    (h : S.AtDigit (fun j => s j) r) (prof : Standard (t.L.state X)) :
    t.C.forward (fun j => fall _ (middle s j) (firstHalf s j)) (t.obj (middle s) X) = ⊥ ∧
    t.C.back (fun j => rise _ (firstHalf s j) (middle s j)) (t.obj (middle s) X) = ⊤ := by
  obtain ⟨_,a,b⟩ := three_boxes h
  letI : S.Brief (lastHalf s) := b.narrow_word
  have lo (j) : firstHalf s j ≤ middle s j := ⟨le_rfl,by simp [firstHalf,middle]⟩
  have hi (j) : lastHalf s j ≤ middle s j := ⟨by simp [lastHalf,middle],le_rfl⟩
  constructor
  · rw [t.forward_obj_low (.of_forall fun j => ⟨lo j,rfl⟩)]
    exact Subtype.ext (prof.cold a le_rfl)
  · refine width_change (R := lastHalf s) t.C _ (fun j => (halves s j).2.1.trans
      (halves s j).2.2.symm) (fun j => Region.len_mono (hi j)) ?_
    have hot : t.obj (lastHalf s) X = ⊤ := Subtype.ext (prof.hot b le_rfl)
    rw [← hot,← t.pane_obj (.of_forall hi)]
    exact (t.C.window_hi (X := fun n => (middle s n).all (I × Bool))
      (.of_forall fun j => ⟨fun _ => hi j,rfl⟩) _).symm

#print axioms extremal
end AbsoluteHodge.Bridge.RankTest
