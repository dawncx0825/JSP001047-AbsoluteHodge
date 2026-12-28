module
public import Bridge.ScreenPPStripes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison

/-! Section 5.4, the size argument on one-sided bands.
One extremal half and the total gain force the entire profile. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand SchwarzBounds
open scoped Alphabet
variable [Lens] [Nesting] [Digit] {Ω I : Type} [Finite I]
    {B : Batch Ω} [B.VanishingBatch] {t : Therm} {K : LogScale B.U}
    {a : FullBand B t I} {D : ℝ}

def Balance (a : FullBand B t I) (D : ℝ) : Prop :=
  ∀ {R : Ω → Region} {r : ℝ}, D ≤ r → B.Box R (-r) r →
    a.gain R = algebraMap ℝ _ (Nat.card I * t.width * r)

def LeftCold (a : FullBand B t I) : Prop :=
  ∀ {R : Ω → Region} {l u : ℝ}, B.Box R l u → u ≤ 0 → a.onBand R = Obj.anchor _ _ t.l

def RightHot (a : FullBand B t I) : Prop :=
  ∀ {R : Ω → Region} {l u : ℝ}, B.Box R l u → 0 ≤ l → a.onBand R = Obj.anchor _ _ t.u

theorem complete_sides (tr : B.Trace K) (bal : Balance a D)
    (one : LeftCold a ∨ RightHot a) : a.Sides 0 := by
  intro J l u box
  obtain ⟨r,hr⟩ := exists_gt (max (max 0 D) (max (-l) u))
  obtain ⟨⟨r0,rd⟩,rl,ru⟩ := (max_lt_iff.trans (and_congr max_lt_iff max_lt_iff)).mp hr
  have zero : B.AtDigit (fun _ => 0) 0 := by simp [OAI.Analysis.Scale.AtDigit]
  let R := fun i => Region.mk (min (Digit.place K (-r) i) 0) (max (Digit.place K r i) 0)
    ((min_le_right ..).trans (le_max_right ..))
  have wide : B.Box R (-r) r := by
    have left := (tr.place_at (-r)).min zero
    have right := (tr.place_at r).max zero
    rw [min_eq_left (neg_nonpos.mpr r0.le)] at left
    rw [max_eq_left r0.le] at right
    exact ⟨left,right⟩
  let L := fun i => (R i).low 0
  let H := fun i => (R i).high 0
  have low : B.Box L (-r) 0 := by
    simpa only [min_eq_right r0.le,max_eq_right (neg_nonpos.mpr r0.le)] using wide.low zero
  have high : B.Box H 0 r := by
    simpa only [min_eq_right r0.le,max_eq_right (neg_nonpos.mpr r0.le)] using wide.high zero
  have sum : a.gain L + a.gain H = algebraMap ℝ _ (Nat.card I * t.width * r) :=
    (gain_chop a R (fun _ => 0)).symm.trans (bal rd.le wide)
  have pair : a.gain L = 0 ∧ a.gain H = algebraMap ℝ _ (Nat.card I * t.width * r) := by
    rcases one with c | h
    · have eq : a.gain L = 0 := sub_eq_zero.mpr (congrArg _ (c low le_rfl))
      rw [eq,zero_add] at sum
      exact ⟨eq,sum⟩
    · have eq := (gain_high high).mp (h high le_rfl)
      rw [sub_zero] at eq
      rw [eq] at sum
      exact ⟨add_right_cancel (sum.trans (zero_add _).symm),eq⟩
  constructor
  · intro hj
    apply gain_low
    exact (a.gain_le (J := J) (K := L)
      (by rw [low.coordLo,box.coordLo]; exact algebraMap_mono _ (by linarith))
      (by rw [low.coordHi,box.coordHi]; exact algebraMap_mono _ hj)).trans pair.1.le
  · intro hj
    let Z := fun i => J i ⊔ H i
    have bz : B.Box Z 0 r := by
      simpa only [min_eq_right hj,max_eq_right ru.le] using box.sup high
    have same : a.gain Z = a.gain H := a.gain_congr
      (bz.coordLo.trans high.coordLo.symm) (bz.coordHi.trans high.coordHi.symm)
    have de := a.gain_sub_le (J := J) (K := Z) (.of_forall fun _ => le_sup_left)
    rw [same,pair.2,bz.coordHi,bz.coordLo,map_zero,sub_zero] at de
    rw [gain_high box,map_mul,map_sub,← box.coordHi,← box.coordLo]
    apply le_antisymm (a.gain_bound J)
    simp only [map_mul] at de ⊢
    linear_combination de

#print axioms complete_sides
end AbsoluteHodge.Bridge.PP
