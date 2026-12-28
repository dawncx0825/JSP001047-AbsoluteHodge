module
public import Bridge.K1MarkTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Convergence
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrderProof

/-! Pin the prescribed frame, at its specified sector and level.
First emit a point of the high-level cover, then correct it by a lift
of the unique change of frame on the prescribed quotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux PuiseuxBounds
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {j : B.B}

lemma chart_branch (r : L.InitialConstraint e j none) (hr : r.Upper)
    (σ : qbar →+* ℂ) (z : ℂ) :
    Branch (a.setting (B.key j) σ z) e (hr.sprinkle σ) := by
  have h := hr.branch σ z
  simpa [Hour.setting,vo,Hour.path] using h

lemma pin_frame (r : L.InitialConstraint e j none) (hr : r.Upper) :
    ∃ r' : L.InitialConstraint e j none, L.Pinned r' := by
  let S := L.grip j
  let F := (B.f j).levels L.K.len
  let x := S.frame.comp (algebraMap (B.f j).C.B F)
  let y : Sol x F := ⟨S.frame,fun _ => rfl⟩
  obtain ⟨u,emit⟩ := (chart_branch r hr qbar.val.toRingHom S.z).emits S.reports
  obtain ⟨g,hg⟩ := (F.bijective_pushSol (u.comp (L.drop j).ψ)).2 y
  obtain ⟨A,rfl⟩ := DipFacts.of_prerequisites.surj (B.f j).I L.le_bar g
  refine ⟨r.push A,?_,(L.F j).push A u.toRingHom,?_,?_⟩
  · exact fun f => hr ((L.F j).act A⁻¹ f)
  · exact fun f => emit ((L.F j).act A⁻¹ f)
  · rw [(L.drop j).push_comp]
    exact congrArg (fun z : Sol x F => z.toRingHom) hg

lemma arrives_frame {r : L.InitialConstraint e j none} (hp : L.Pinned r)
    {i : I} (p : a.Choice i) (z : ℂ) : L.Align p z r := by
  obtain ⟨upper,x,pins,eq⟩ := hp
  intro h
  have follows := pins.follows h.pins (α := p.aut.toRingHom) rfl upper
  have f : Follows (a.start (B.key j) (L.grip j).z) (a.setting (B.key j) p.σ z)
      p.aut.toRingHom x h.hear := by
    simpa [Hour.start,Hour.setting,vo,Hour.path] using follows
  have g := f.comp (RingHom.id _) (L.drop j).ψ.toRingHom (fun a => (L.drop j).ψ.commutes a)
  unfold Hour.SectorChart.Arrives
  rw [← eq]
  exact g

end AbsoluteHodge.Bridge.K1
