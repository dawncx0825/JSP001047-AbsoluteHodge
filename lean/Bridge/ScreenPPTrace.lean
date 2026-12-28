module
public import Bridge.ScreenPPLitCuts
public import Bridge.ScreenPPIgnition

/-! Apply uniqueness of the optimizer to the four query families. This establishes all six slicing identities and the full traced activation for an arbitrary activated seed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter _root_.Topology LimitStates CuspComparison FullBand

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {ι : Type} [Fintype ι] {κ : Type} [Finite κ] {q : κ → Query ι}
    {a : Activation B} {m : ∀ i, Meter (B.arena i)}

lemma champion_slices (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (r : Listens K m q) {x g : ∀ t, FullBand B t ι}
    (h : ∀ t, 0 < t.width → Champion K m q (g t) (x t)) : Activation.Slices x where
  low t v hw := by
    have l : 0 < t.width := hw.trans_le (sub_le_sub_right v.2.2 t.l)
    have d := (h t l).low tr s v l
    have e := h (t.bottom v) hw
    rw [d.stamp.uniq e.stamp] at d
    exact d.uniq tr r e
  high t v hw := by
    have l : 0 < t.width := hw.trans_le (sub_le_sub_left v.2.1 t.u)
    have d := (h t l).high tr s v l
    have e := h (t.top v) hw
    rw [d.stamp.uniq e.stamp] at d
    exact d.uniq tr r e

lemma stamp_slices {g : ∀ t, FullBand B t ι} (h : ∀ t, (g t).StepAt 0) : Activation.Slices g where
  low t v _ := ((h t).sliceLow v).uniq (h _)
  high t v _ := ((h t).sliceHigh v).uniq (h _)

lemma champion_edge {g x : FullBand B t ι} {f : BandFamily B t ι} {p : Query ι}
    (st : g.StepAt 0) (h : Activation.Edge g x) (r : f.Shows x) (e : scan K m t f.full p) :
    Champion K m (fun _ : Unit => p) g x :=
  ⟨st,heard r (fun _ => e),h.le,h.pure,by simpa using h.length⟩

theorem traced_seed (h : a.ActivatedSeed K) :
    a.TracedActivation K CuspComparison.bound := by
  have d := fun (t : Therm) (ht : 0 < t.width) => ignition h ht
  obtain ⟨tr,m,s,g⟩ := h
  refine ⟨tr,d,stamp_slices B.step_m,stamp_slices B.step_mc,?_,?_,?_,?_⟩
  · apply champion_slices tr s (q := fun _ : Unit => reQ)
      (lift_round s s.season.realRound) (g := B.M)
    exact fun t ht => champion_edge (B.step_m t) (d t ht).red_edge (d t ht).shows_r
      (lamp_audible s g ht).1
  · have y := s.season.fullRound (qs := @coordQ Duo _) (le_refl 0)
      (fun _ _ hs => coord_blocks (Straddles.radial' hs))
    apply champion_slices tr s (lift_round s y) (g := B.MC)
    intro t ht
    obtain ⟨e,l,_,p⟩ := paired (d t ht).red_edge (B.step_mc t).pure
    exact ⟨B.step_mc t,(joint_test tr s g ht).1,e,p,by simpa [Duo,two_mul] using l⟩
  · apply champion_slices tr s (q := fun _ : Unit => plusQ)
      (lift_round s (s.season.duoRound Complex.I)) (g := B.MC)
    exact fun t ht => champion_edge (B.step_mc t) (d t ht).plus_edge (d t ht).shows_p
      (lamp_audible s g ht).2.1
  · apply champion_slices tr s (q := fun _ : Unit => minusQ)
      (lift_round s (s.season.duoRound (-Complex.I))) (g := B.MC)
    exact fun t ht => champion_edge (B.step_mc t) (d t ht).minus_edge (d t ht).shows_n
      (lamp_audible s g ht).2.2

end AbsoluteHodge.Bridge.PP
