module
public import Bridge.ScreenPPDiagonal
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Metric
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.PureClip
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalActivation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs

/-! Control both shifted defects and prove that interleaving with a pure point determines every strict interior slice. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open LimitStates Filter FullBand
open scoped Topology

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω I : Type} [Finite I] {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {x y z : FullBand B t I} {r s p q : ℝ}

def NearShift (x y : FullBand B t I) (r : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → x.Dshift s y + y.Dshift s x ≤ algebraMap ℝ _ r

lemma shift_anti (x y : FullBand B t I) (hr : 0 ≤ r) (h : r ≤ s) :
    x.Dshift s y ≤ x.Dshift r y := by
  rw [← B.below_le, ← full_Dshift x y (hr.trans h), ← full_Dshift x y hr]
  exact Obj.D_mono_left (Obj.shift_mono_right _ (neg_le_neg h)) _

lemma shift_triangle (x y z : FullBand B t I) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    x.Dshift (r+s) z ≤ x.Dshift r y + y.Dshift s z := by
  rw [← B.below_le, map_add, ← full_Dshift x y hr, ← full_Dshift y z hs,
    ← full_Dshift x z (add_nonneg hr hs), ← Obj.D_shift (x.full.shift (-r)) y.full (-s), Obj.shift_shift, neg_add]
  exact Obj.D_triangle ..

namespace NearShift

omit [B.VanishingBatch] in
lemma symm (h : NearShift x y r) : NearShift y x r := by
  intro s hs
  rw [add_comm]
  exact h s hs

omit [B.VanishingBatch] in
lemma mono (h : NearShift x y p) (le : p ≤ q) : NearShift x y q :=
  fun s hs => (h s hs).trans (algebraMap_mono _ le)

lemma triangle (h : NearShift x y p) (g : NearShift y z q) : NearShift x z (p+q) := by
  intro s hs
  have he := (half_pos hs).le
  have k := add_le_add (shift_triangle x y z he he) (shift_triangle z y x he he)
  rw [add_halves] at k
  rw [map_add]
  refine k.trans ?_
  rw [add_comm (z.Dshift _ y), add_add_add_comm]
  exact add_le_add (h _ (half_pos hs)) (g _ (half_pos hs))

lemma of_span (h : x.D y + y.D x ≤ algebraMap ℝ _ p) : NearShift x y p :=
  fun _ hs => (add_le_add (shift_anti x y le_rfl hs.le)
    (shift_anti y x le_rfl hs.le)).trans h

lemma of_sq (h : x.sq y = 0) : NearShift x y 0 := by
  have aux {x y : FullBand B t I} (d : x.sq y = 0) (s : ℝ) (hs : 0 < s) :
      x.Dshift s y = 0 := by
    rw [← B.below_zero, ← full_Dshift x y hs.le, ← Obj.le_def]
    exact Obj.shift_le_of_sq_eq_zero (by rw [full_sq,d,map_zero]) hs
  intro s hs
  rw [aux h s hs, aux ((sq_comm ..).trans h) s hs, map_zero, add_zero]

lemma zero (h : NearShift x y 0) (hs : 0 < s) : x.Dshift s y = 0 := by
  have p := h _ hs
  rw [map_zero] at p
  exact le_antisymm ((le_add_of_nonneg_right (y.Dshift_nonneg x s hs.le)).trans p)
    (x.Dshift_nonneg y s hs.le)

lemma lower (h : NearShift x y 0) (hs : 0 < s) : x.full.shift (-s) ≤ y.full := by
  rw [Obj.le_def, full_Dshift x y hs.le, h.zero hs, map_zero]

lemma clip (h : NearShift x y 0) (hx : x.Pure)
    {l u : ℝ} (hl : t.l < l) (hu : u < t.u) (le : l ≤ u) :
    Obj.clip l u x.full = Obj.clip l u y.full := by
  have hp : x.full.PureOn t.l t.u := by simpa only [fullIn_default] using hx default
  exact hp.clip_eq (fun _ hs => ⟨h.lower hs, Obj.le_shift_iff.mpr (h.symm.lower hs)⟩) hl le hu

end NearShift

end AbsoluteHodge.Bridge.PP
