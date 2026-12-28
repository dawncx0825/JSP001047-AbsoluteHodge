module
public import Bridge.ScreenPPSeat

/-! Derive the complementary activation diamond and its two resolved edges from the seed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter _root_.Topology LimitStates CuspComparison FullBand
open scoped Alphabet

attribute [local instance] FullBandLaws.holds FullBand.Nesting.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {a : Activation B} {m : ∀ i, Meter (B.arena i)}

lemma reflected_residue (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : a.PhaseSeeds K m) (ht : 0 < t.width)
    (J : Ω → Region) (b : B.Box J (-1) 0) : (B.MC t).Resolved (a.RC t) J := by
  unfold LimitStates.Batch.MC Activation.RC
  rw [toComplex_eq,toComplex_eq]
  exact (Resolved.pile fun _ => real_residue tr s h ht J b).reindex _

lemma around {x y z : ComplexBand B t Unit} (h : Activation.Edge z x) (g : Activation.Edge z y)
    (m : x ⊓ y = z) : Activation.Edge x (x ⊔ y) := by
  have d : x.D y = algebraMap ℝ _ t.width := by rw [D_via_inf,m,h.length]
  apply edge_of_numbers h.pure le_sup_left
  · rw [length_sup,d]
    linear_combination g.length - h.length
  · rw [sup_comm, sq_opposite,inf_comm,m,g.sq]

theorem ignition (h : a.ActivatedSeed K) (ht : 0 < t.width) :
    a.Diamond K t (CuspComparison.bound t) := by
  obtain ⟨r,p,n⟩ := corners h ht
  obtain ⟨tr,m,s,g⟩ := h
  obtain ⟨red,plus,minus,er,ep,en⟩ := flare tr s g ht
  obtain ⟨meet,join⟩ := doubled tr s g ht
  have band := reflected_residue tr s g ht _ (pocket_box tr)
  have profile : (B.MC t).Profile 0 := (B.step_mc t).profile (by
    apply tendsto_const_nhds.congr
    intro i
    simp)
  refine ⟨red,plus,minus,er,ep,en,r, real_residue tr s g ht,p,n,?_,?_,(B.step_m t).pure,
    ⟨meet,join,(B.step_mc t).pure,profile,_,pocket_box tr,band⟩,?_,?_,?_⟩
  · rw [← join,sup_comm]
    exact around n p ((inf_comm ..).trans meet)
  · rw [← join]
    exact around p n meet
  · rw [D_via_inf,meet,p.length]
  · rw [D_via_inf,inf_comm,meet,n.length]
  · rw [sq_comm, sq_via_inf, meet, p.sq, n.sq, two_mul,map_add]

end AbsoluteHodge.Bridge.PP
