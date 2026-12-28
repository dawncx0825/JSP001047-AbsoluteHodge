module
public import Bridge.K1Twist
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Convergence
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Turn
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold

/-! Identify the rotation of the formal high-level cover with the
specific root-sector monodromy at the requested lower level. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems Puiseux LaurentSeries
open scoped Alphabet

private lemma follows_unique {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Algebra.Etale A B] {s t : Setting A} {x : A →+* ℂ}
    (report : s.Reports x) {u v w : B →+* ℂ} {σ : ℂ →+* ℂ}
    (h : Follows s t σ u v) (h' : Follows s t σ u w) : v = w := by
  obtain ⟨e,f,bf,ef,ff⟩ := h
  obtain ⟨d,g,bg,eg,fg⟩ := h'
  have same := (solution_eq_iff (u := u) (v := u) report bf ef bg eg).mp rfl
  have ev : Emits t e ((mapHom σ).comp f) v := ff
  exact (ev.move ((same_map_iff σ).2 same)).unique fg

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {j : B.B}

private lemma wind_unique (S : a.SectorChart (B.key j) L.K.len)
    {g : L.Gauge j} (h : S.Winds g) : g = S.wind := by
  have h' : S.Winds S.wind := Classical.epsilon_spec ⟨_,h⟩
  let F := (B.f j).levels L.K.len
  let x := S.frame.comp (algebraMap (B.f j).C.B F)
  let y : Sol x F := ⟨S.frame,fun _ => rfl⟩
  have eq := follows_unique S.reports h h'
  apply (F.bijective_pushSol y).1
  exact Sol.ext fun z => DFunLike.congr_fun eq z

lemma rotate_grip {r : L.InitialConstraint e j none} (pinned : L.Pinned r)
    {A : L.G j} (rotate : (HodgeBounds.tint e 1).comp r.π = (L.F j).push A r.π) :
    L.red j A = (L.grip j).wind := by
  obtain ⟨upper,x,pins,eq⟩ := pinned
  let z := (L.grip j).z
  have moved : r.Pins qbar.val.toRingHom (z+1) ((L.F j).push A x) := by
    intro f
    have h := pins ((L.F j).act A⁻¹ f)
    change HasSumAt (mapHom qbar.val.toRingHom (vein (((L.F j).push A r.π) f)))
      (q (z / (e.val : ℂ))) (((L.F j).push A x) f) at h
    rw [← rotate,RingHom.comp_apply,twist_vein,hasSumAt_rescale,coe_wheelRoot,mul_comm] at h
    rw [add_div,q_add]
    exact h
  have f := pins.follows moved (α := RingHom.id ℂ) rfl upper
  have g : Follows (a.start (B.key j) z) (a.start (B.key j) (z+1))
      (RingHom.id ℂ) x ((L.F j).push A x) := by
    simpa [Hour.start,Hour.setting,vo,Hour.path,z] using f
  have drop := g.comp (RingHom.id _) (L.drop j).ψ.toRingHom (fun a => (L.drop j).ψ.commutes a)
  apply wind_unique (L := L) (j := j)
  unfold Hour.SectorChart.Winds
  rw [← eq]
  have aux : ((L.F j).push A x).comp (L.drop j).ψ.toRingHom =
      ((B.f j).levels L.K.len).push (L.red j A) (x.comp (L.drop j).ψ.toRingHom) :=
    (L.drop j).push_comp A x
  rw [aux] at drop
  exact drop

end AbsoluteHodge.Bridge.K1
