module
public import Bridge.ScreenPPWindowRate
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitHeight

/-! The real and conjugate optima saturate the distance bound. Their length and purity then follow from the step at zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter _root_.Topology LimitStates CuspComparison FullBand
open scoped Alphabet

attribute [local instance] FullBandLaws.holds StepMotion.holds ShearOne.of_prerequisites

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {I : Type} [Fintype I] {u : LimitStates.Inner Ω}
    {a b : FullBand B t I} {x : BandFamily B t I} {q : Query I}
    {m : ∀ i, Meter (B.arena i)} {d : Bond} {v : ∀ i, DepthState (B.arena i) I (K.height i)}

lemma surface_sq (tr : B.Trace K) (hx : x.Shows a) (hb : b.StepAt 0)
    (ho : Optimum B.U K.height m t q (fun i => (x i).rho)) :
    b.sq a = algebraMap ℝ _ (t.width ^ 2) := by
  rw [sq_comm, ← step_rate tr (hx.fullIn default) hb (sq_nonneg _)]
  exact ho.distance.mono_left (fun _ hs => Inner.via_limit B.U default hs)

lemma lamp_length (tr : B.Trace K) (hx : x.Shows a) (hb : b.StepAt 0)
    (h : Bright B.U K.height m q v x) :
    a.length - b.length ≤ algebraMap ℝ _ t.width := by
  have e : b.length = 0 := by rw [hb.length]; simp [B.eval_const]
  rw [e, sub_zero, ← hx.length, BandFamily.length]
  obtain ⟨C,g⟩ := h.bounds
  refine (B.eval_mono (g.mono (fun _ hi => hi.1))).trans_eq ?_
  have z : B.eval (fun i => Real.log (K.height i)) = algebraMap ℝ _ 1 :=
    B.eval_tendsto_iff.mpr <| tendsto_const_nhds.congr (fun i => (tr.weight_log i).symm)
  rw [Scale.eval_add, Scale.eval_const_mul, z, B.eval_const, add_zero, map_one, mul_one]

lemma lamp_edge (tr : B.Trace K) (ht : 0 < t.width)
    (hx : x.Shows a) (hb : b.StepAt 0)
    (he : Activation.MaxwellEstimates K d x) (h : Bright B.U K.height m q v x) :
    Activation.Edge b a := by
  have le : b ≤ a := hb.le_high ⟨_,d,hx,.of_forall he.tails⟩ (.of_forall fun _ => le_rfl)
  have sq := surface_sq tr hx hb h.optimum
  have upper := lamp_length tr hx hb h
  have mul : algebraMap ℝ (Ht B.U) t.width * (a.length - b.length) = b.sq a := by
    apply le_antisymm _ (sq_le_of_le le)
    rw [sq, map_pow, pow_two]
    exact mul_le_mul_of_nonneg_left upper (by simpa using (algebraMap_strictMono (Ht B.U)) ht |>.le)
  have sat := Saturated.of_sq_ge le ((Local.iff_of_le le).mpr ⟨_,upper⟩) mul.le
  refine ⟨sat.pure_iff.mp hb.pure,le,?_,sq⟩
  rw [sq, map_pow, pow_two] at mul
  exact mul_left_cancel₀ (by simpa using ((algebraMap_strictMono (Ht B.U)) ht).ne') mul

lemma edge_of_numbers (hb : b.Pure) (le : b ≤ a)
    (l : a.length - b.length = algebraMap ℝ _ t.width)
    (sq : b.sq a = algebraMap ℝ _ (t.width ^ 2)) : Activation.Edge b a := by
  have sat := Saturated.of_sq_ge le ((Local.iff_of_le le).mpr ⟨_,l.le⟩)
    (by rw [l,sq, map_pow, pow_two])
  exact ⟨sat.pure_iff.mp hb,le,l,sq⟩

theorem corners {s : Activation B} (h : s.ActivatedSeed K) (ht : 0 < t.width) :
    Activation.Edge (B.M t) (s.R t) ∧ Activation.Edge (B.MC t) (s.P t) ∧
    Activation.Edge (B.MC t) (s.N t) := by
  obtain ⟨tr,m,z,p⟩ := h
  obtain ⟨red,plus,minus,er,ep,en⟩ := flare tr z p ht
  have r := (FullBand.maxwell_live (.of_forall er.localized) (.of_forall red)).shows
  have u := (FullBand.cmaxwell_live (.of_forall ep.localized) (.of_forall plus)).shows
  have w := (FullBand.cmaxwell_live (.of_forall en.localized) (.of_forall minus)).shows
  have e : Activation.Edge (B.MC t) (s.P t) := by
    obtain ⟨v,hv,hp⟩ := p.plus t ht
    have l : Bright B.U K.height m plusQ v (s.plus t) := by
      rw [hp]
      exact ((radiance.applies z t).complex hv).1.1
    exact lamp_edge tr ht u (B.step_mc t) ep l
  refine ⟨?_,e,?_⟩
  · obtain ⟨v,hv,hp⟩ := p.red t ht
    have l : Bright B.U K.height m reQ v (s.red t) := by
      rw [hp]
      exact ((radiance.applies z t).real hv).1.1
    exact lamp_edge tr ht r (B.step_m t) er l
  · have eq : s.N t = (s.P t).reindex switch :=
      w.eq_of_eventuallyEq (u.reindex switch) (.of_forall fun i => reflect (plus i))
    have eq' := ((B.step_mc t).reindex switch).uniq (B.step_mc t)
    have mono : B.MC t ≤ s.N t := (B.step_mc t).le_high ⟨_,_,w,.of_forall en.tails⟩
      (.of_forall fun _ => le_rfl)
    apply edge_of_numbers (B.step_mc t).pure mono
    · rw [eq, FullBand.length_reindex, e.length]
    · rw [eq, ← eq', FullBand.sq_reindex, e.sq]

end AbsoluteHodge.Bridge.PP
