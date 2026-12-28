module
public import Bridge.K1Wind
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Noncollision
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock

/-! The arithmetic and marked frames live in the same fiber. Their
relative deck transformation is constant along a connected family. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems PuiseuxBounds
open scoped Alphabet

lemma single_push {A G : Type} [CommRing A] [Group G]
    (F : MarkedSystems.Torsor A G) (y z : F →+* ℂ)
    (same : y.comp (algebraMap A F) = z.comp (algebraMap A F)) :
    ∃! g, F.push g y = z := by
  let x := y.comp (algebraMap A F)
  let Y : Sol x F := ⟨y, fun _ => rfl⟩
  let Z : Sol x F := ⟨z, fun i => DFunLike.congr_fun same.symm i⟩
  obtain ⟨g,hg⟩ := (F.bijective_pushSol Y).2 Z
  exact ⟨g,congrArg Sol.toRingHom hg,fun k hk =>
    (F.bijective_pushSol Y).1 ((Sol.ext fun i => DFunLike.congr_fun hk i :
      F.pushSol k Y = Z).trans hg.symm)⟩

lemma push_constant {A G X : Type} [CommRing A]
    [Group G] [Finite G] [TopologicalSpace X] [PreconnectedSpace X]
    (F : MarkedSystems.Torsor A G) (y z : X → F →+* ℂ)
    (hy : ∀ f, Continuous (fun t => y t f)) (hz : ∀ f, Continuous (fun t => z t f))
    (same : ∀ t, (y t).comp (algebraMap A F) = (z t).comp (algebraMap A F))
    {g : G} {u : X} (start : F.push g (y u) = z u) (v : X) : F.push g (y v) = z v := by
  let E (a : G) := {t | F.push a (y t) = z t}
  have hc (a : G) : IsClosed (E a) := by
    have h : E a = ⋂ f : F, {t | y t (F.act a⁻¹ f) = z t f} := by
      ext t
      rw [Set.mem_iInter]
      exact ⟨fun e f => DFunLike.congr_fun e f, fun e => RingHom.ext e⟩
    rw [h]
    exact isClosed_iInter fun f => isClosed_eq (hy _) (hz _)
  have op : IsOpen (E g) := by
    rw [← isClosed_compl_iff]
    have h : (E g)ᶜ = ⋃ a : {a // a ≠ g}, E a.1 := by
      ext t
      rw [Set.mem_iUnion,Set.mem_compl_iff]
      have h := single_push F (y t) (z t) (same t)
      constructor
      · intro no
        obtain ⟨b,hb⟩ := h.exists
        exact ⟨⟨b,fun e => no (e ▸ hb)⟩,hb⟩
      · rintro ⟨b,hb⟩ hg
        exact b.2 (h.unique hb hg)
    rw [h]
    exact isClosed_iUnion_of_finite fun a => hc _
  have all := IsClopen.eq_univ ⟨hc g,op⟩ ⟨u,start⟩
  change v ∈ E g
  rw [all]
  exact Set.mem_univ _

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {i : I} {p : a.Choice i}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+} {t : Tent V}

lemma track_tuning {loc D} (ha : a.AdmissibleStage t.m) (h : a.Track p loc D t.m.size)
    {s : ℂ} (hs : ‖s‖ < t.m.size) :
    Tuning V.sheet a.b p.σ s (loc (a.place p s)) := by
  have hd : PuiseuxBounds.Disk V.sheet (p.σ.comp a.b) t.m.size
      (fun z => loc (a.place p z)) := by
    refine ⟨t.m.size_pos, ?_,?_,fun x _ r => (h.analytic _ r x).differentiableAt⟩
    · simp only [ha.zero,h.start]
    · intro z hz
      simpa only [h.start] using h.moves z hz
  exact tune_disk ((PuiseuxBounds.Principle.of_prerequisites root_law).motion _) hd hs

lemma mark_lies {loc D} (h : a.Track p loc D t.m.size)
    {s : ℂ} (hs : ‖s‖ < t.m.size) {j : V.J} {z : ℂ} {y : (V.f j).P.Y}
    (hy : (V.f j).P.co y = (a.place p s,z)) (n : ℕ) :
    (V.f j).Lies ((a.stop p).fr j n y) (loc (a.place p s)) z := by
  have hb : (V.f j).P.base y = a.place p s := congrArg Prod.fst hy
  have hw : (V.f j).P.z y = z := congrArg Prod.snd hy
  rw [← hb,← hw]
  exact (h.shown j).lies n y (hb.symm ▸ h.lands _ hs)

lemma node_fiber (D : L.Hears t p e) (r : L.Rig t.g e)
    (house : House t a) {u : t.Seat} (c : B.Cast p u)
    (j : B.B) (k : B.rank j) (n : t.g.Node (B.key j) k) :
    ∃! g, (L.F j).push g ((D.performance r (u.audible e)).point j k n) =
      (L.betti c).point j k n := by
  obtain ⟨loc,U,h⟩ := house.ha.holds p
  have hy := mark_lies (t := t) h.toTrack u.ms (j := B.key j) (c.at_node j k n) L.bar
  have tune := track_tuning (t := t) house.ha.toAdmissibleStage h.toTrack u.ms
  have safe := D.safe (r.startsAt j _ (t.g.has_node _ k n)) (t.g.has_node _ k n) (u.audible e)
  apply single_push
  apply (B.f j).C.hom_ext
  · exact fun x => (safe.hear_base tune x).trans (hy.base x).symm
  · refine (safe.hear_line tune).trans (Eq.trans ?_ hy.val.symm)
    rw [u.eq,h.node house.ha.toAdmissibleStage _ u.ms]
    cases t.g.node (B.key j) k n <;> simp [Hour.path,Hour.arg]

end AbsoluteHodge.Bridge.K1

