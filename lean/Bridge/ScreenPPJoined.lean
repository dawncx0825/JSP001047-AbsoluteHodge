module
public import Bridge.ScreenPPTie
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts

/-! At the join, both conjugate queries pass. The doubled cost therefore forces the join to equal the complexified real optimizer and the meet to equal the marker. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter _root_.Topology LimitStates CuspComparison FullBand

attribute [local instance] FullBandLaws.holds StateSpace.StepMotion.holds StateSpace.ShearOne.of_prerequisites

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {a : Activation B} {m : ∀ i, Meter (B.arena i)}

lemma lamp_audible (s : AsymptoticMeasurements B.U K.height m)
    (h : a.PhaseSeeds K m) (ht : 0 < t.width) :
    scan K m t (a.red t).full reQ ∧ scan K m t (a.plus t).full plusQ ∧
      scan K m t (a.minus t).full minusQ := by
  obtain ⟨v,hv,r⟩ := h.red t ht
  obtain ⟨w,hw,p⟩ := h.plus t ht
  obtain ⟨l,_⟩ := (radiance.applies s t).real hv
  obtain ⟨f,_,_,g⟩ := (radiance.applies s t).complex hw
  unfold Activation.minus
  rw [r,p]
  exact ⟨scan_radial l.1.optimum.pass,scan_radial f.1.optimum.pass,scan_radial g⟩

lemma joint_test (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : a.PhaseSeeds K m) (ht : 0 < t.width) :
    Heard K m coordQ (a.RC t) ∧ Heard K m coordQ (a.P t ⊔ a.N t) := by
  obtain ⟨red,plus,minus,er,ep,en⟩ := flare tr s h ht
  have r := (FullBand.maxwell_live (.of_forall er.localized) (.of_forall red)).shows
  have u := (FullBand.cmaxwell_live (.of_forall ep.localized) (.of_forall plus)).shows
  have w := (FullBand.cmaxwell_live (.of_forall en.localized) (.of_forall minus)).shows
  obtain ⟨hr,hp,hn⟩ := lamp_audible s h ht
  have c := u.highOut w
  refine ⟨heard r.toComplex (scan_real s hr),heard c (two_tones s ?_ ?_)⟩
  · exact scan_up tr s le_sup_left u.full c.full (full_caps _) (full_caps _) hp
  · exact scan_up tr s le_sup_right w.full c.full (full_caps _) (full_caps _) hn

variable {x y z : ComplexBand B t Unit}

lemma paired {r g : FullBand B t Unit} (h : Activation.Edge g r) (pg : g.toComplex.Pure) :
    g.toComplex ≤ r.toComplex ∧
    r.toComplex.length - g.toComplex.length = algebraMap ℝ _ (t.width + t.width) ∧
    g.toComplex.sq r.toComplex = algebraMap ℝ _ (2 * t.width ^ 2) ∧
    r.toComplex.Pure := by
  have le : g.toComplex ≤ r.toComplex := by
    rw [toComplex_eq,toComplex_eq,reindex_le_reindex,pile_le_iff]
    exact fun _ => h.le
  have len : r.toComplex.length - g.toComplex.length = algebraMap ℝ _ (t.width+t.width) := by
    rw [toComplex_eq,toComplex_eq,length_reindex,length_reindex,length_pile,length_pile,
      Fintype.sum_bool,Fintype.sum_bool,map_add,← h.length]
    abel
  have d : g.toComplex.sq r.toComplex = algebraMap ℝ _ (2 * t.width^2) := by
    rw [toComplex_eq,toComplex_eq,sq_reindex,sq_pile,Fintype.sum_bool,h.sq,two_mul,map_add]
  refine ⟨le,len,d,?_⟩
  have sat := Saturated.of_sq_ge le ((Local.iff_of_le le).mpr ⟨_,len.le⟩)
    (by rw [d,len,← map_mul,show t.width*(t.width+t.width)=2*t.width^2 by ring])
  exact sat.pure_iff.mp pg

lemma joint_bound (h : Activation.Edge z x) (g : Activation.Edge z y) :
    (x ⊔ y).length - z.length ≤ algebraMap ℝ _ (t.width+t.width) := by
  have v := FullBand.valuation x y
  have l := FullBand.length_mono (le_inf h.le g.le)
  rw [map_add]
  linear_combination v + l + h.length + g.length

lemma doubled (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : a.PhaseSeeds K m) (ht : 0 < t.width) :
    a.P t ⊓ a.N t = B.MC t ∧ a.P t ⊔ a.N t = a.RC t := by
  obtain ⟨hr,hp,hn⟩ := corners (show a.ActivatedSeed K from ⟨tr,m,s,h⟩) ht
  obtain ⟨r,k⟩ := joint_test tr s h ht
  obtain ⟨rz,rl,rq,rp⟩ := paired hr (B.step_mc t).pure
  have y := s.season.fullRound (qs := @coordQ Duo _) (le_refl 0)
    (fun _ _ hs => coord_blocks (Straddles.radial' hs))
  have R := lift_round s y
  have cost : R.goal t = 2 * t.width ^ 2 := by
    simp [Round.goal, Duo]
  have ub := joint_bound hp hn
  have le : B.MC t ≤ a.P t ⊔ a.N t := hp.le.trans le_sup_left
  have w := (Local.iff_of_le le).mpr ⟨_,ub⟩
  have est : algebraMap ℝ (Ht B.U) t.width *
      ((a.P t ⊔ a.N t).length - (B.MC t).length) ≤ algebraMap ℝ _ (R.goal t) := by
    rw [cost, show 2*t.width^2 = t.width*(t.width+t.width) by ring, map_mul]
    exact mul_le_mul_of_nonneg_left ub (by simpa using ((algebraMap_strictMono (Ht B.U)) ht).le)
  have e := (sq_le_of_le le).trans est
  rw [sq_comm] at e
  have q := (k.test tr R (B.step_mc t) e w.symm).1
  rw [sq_comm] at q
  have sat := Saturated.of_sq_ge le w (est.trans_eq q.symm)
  have l : a.P t ⊔ a.N t = a.RC t := by
    apply same_winners tr R (B.step_mc t) k r
      (sat.pure_iff.mp (B.step_mc t).pure) rp le rz w.symm
      ((Local.iff_of_le rz).mpr ⟨_,rl.le⟩).symm e
    rw [cost,sq_comm]
    exact rq.le
  refine ⟨(eq_of_length_le (le_inf hp.le hn.le) ?_).symm,l⟩
  have v := FullBand.valuation (a.P t) (a.N t)
  rw [l] at v
  rw [map_add] at rl
  exact le_of_eq (by linear_combination v + hp.length + hn.length - rl)

end AbsoluteHodge.Bridge.PP
