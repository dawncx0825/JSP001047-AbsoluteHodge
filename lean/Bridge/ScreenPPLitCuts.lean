module
public import Bridge.ScreenPPFilter

/-! Compute both sliced lengths of a pure optimizer above a step. Each slice is again an optimizer for the same queries. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter _root_.Topology LimitStates CuspComparison FullBand
open scoped Alphabet

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {ι : Type} [Fintype ι] {κ : Type} [Finite κ] {q : κ → Query ι}
    {a b g : FullBand B t ι}
    {m : ∀ i, Meter (B.arena i)}

structure Champion (K : LogScale B.U) (m : ∀ i, Meter (B.arena i)) (q : κ → Query ι)
    (g a : FullBand B t ι) : Prop where
  stamp : g.StepAt 0
  plays : Heard K m q a
  le : g ≤ a
  pure : a.Pure
  length : a.length - g.length = algebraMap ℝ _ (Nat.card κ * t.width)

namespace Champion

omit [Finite κ] in
lemma below (r : Listens K m q) (h : Champion K m q g a) :
    a.sq g ≤ algebraMap ℝ _ (r.goal t) := by
  rw [sq_comm]
  apply (sq_le_of_le h.le).trans
  rw [h.length,← map_mul,Round.goal,show t.width * (Nat.card κ * t.width) =
    (Nat.card κ:ℝ) * t.width ^ 2 by ring]

lemma uniq (tr : B.Trace K) (r : Listens K m q)
    (h : Champion K m q g a) (j : Champion K m q g b) : a = b :=
  same_winners tr r h.stamp h.plays j.plays h.pure j.pure h.le j.le
    ((Local.iff_of_le h.le).mpr ⟨_,h.length.le⟩).symm
    ((Local.iff_of_le j.le).mpr ⟨_,j.length.le⟩).symm
    (h.below r) (j.below r)

omit [Finite κ] in
lemma cut (h : Champion K m q g a) (v : t.Span) (ht : 0 < t.width) :
    (a.sliceLow v).length - (g.sliceLow v).length =
      algebraMap ℝ _ (Nat.card κ * (t.bottom v).width) := by
  have f := h.pure default
  have e := h.stamp.pure default
  rw [fullIn_default] at f e
  rw [← B.below_eq, ← full_length_sub,full_sliceLow,full_sliceLow,
    f.length_inf_anchor v.2.1 v.2.2,e.length_inf_anchor v.2.1 v.2.2,add_sub_add_left_eq_sub,
    ← mul_sub,sub_sub_sub_cancel_right,full_length_sub,h.length,B.below_real,
    B.below_real,← map_mul]
  congr 1
  change ((v:ℝ)-t.l)/t.width*(Nat.card κ*t.width) = (Nat.card κ:ℝ)*((v:ℝ)-t.l)
  field_simp

omit [Finite κ] in
lemma cut' (h : Champion K m q g a) (v : t.Span) (ht : 0 < t.width) :
    (a.sliceHigh v).length - (g.sliceHigh v).length =
      algebraMap ℝ _ (Nat.card κ * (t.top v).width) := by
  have d : (a.sliceHigh v).length - (g.sliceHigh v).length =
      (a.length - g.length) - ((a.sliceLow v).length - (g.sliceLow v).length) := by
    rw [← B.below_eq,← full_length_sub,map_sub,← full_length_sub,← full_length_sub,
      full_sliceLow,full_sliceLow,full_sliceHigh,full_sliceHigh,Obj.length_sup,Obj.length_sup,
      Obj.D_via_inf,Obj.D_via_inf]
    abel
  rw [d,h.cut v ht,h.length,← map_sub]
  congr 1
  change (Nat.card κ:ℝ) * (t.u-t.l) - Nat.card κ * ((v:ℝ)-t.l) = Nat.card κ*(t.u-(v:ℝ))
  ring

omit [Finite κ] in
lemma low (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : Champion K m q g a) (v : t.Span) (ht : 0 < t.width) :
    Champion K m q (g.sliceLow v) (a.sliceLow v) := by
  refine ⟨h.stamp.sliceLow _, h.plays.low tr s h.pure v,?_,?_,h.cut v ht⟩
  · rw [← full_le_full,full_sliceLow,full_sliceLow]
    exact inf_le_inf_right _ (full_le_full.mpr h.le)
  · intro u
    rw [fullIn_sliceLow]
    exact (h.pure u).inf_anchor v.2.1 v.2.2

omit [Finite κ] in
lemma high (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : Champion K m q g a) (v : t.Span) (ht : 0 < t.width) :
    Champion K m q (g.sliceHigh v) (a.sliceHigh v) := by
  refine ⟨h.stamp.sliceHigh _, h.plays.high tr s h.pure v,?_,?_,h.cut' v ht⟩
  · rw [← full_le_full,full_sliceHigh,full_sliceHigh]
    exact sup_le_sup_right (full_le_full.mpr h.le) _
  · intro u
    rw [fullIn_sliceHigh]
    exact (h.pure u).sup_anchor v.2.1 v.2.2

end Champion

end AbsoluteHodge.Bridge.PP
