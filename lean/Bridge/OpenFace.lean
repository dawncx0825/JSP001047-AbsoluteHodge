module
public import Bridge.OpenCoord
public import Bridge.OpenAxis
public import OAI.NumberTheory.Transcendence.Geo.An.Set
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Reg

/-! Retractions onto a face of the intersection cube can be chosen
to preserve every subface. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Filter Set Topology
open TopologicalSpace (Opens)
open OAI.NumberTheory.Transcendence Analytic
set_option maxHeartbeats 1700000
variable {ι : Type} [LinearOrder ι] {S : Scheme.{0}} {X : Cube ι ⥤ SFT S}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D) (s : S.pt ℂ)

abbrev leg (X : Cube ι ⥤ SFT S) (s : S.pt ℂ) (a : Cube ι) :=
  (X.map (Cube.stop a)).an s
abbrev edge (X : Cube ι ⥤ SFT S) (s : S.pt ℂ) (a : Cube ι) (i : ι) :=
  (X.map (step a i)).an s

theorem leg_edge (a : Cube ι) (i : ι) (x) :
    leg X s a (edge X s a i x) = leg X s (more a i) x := by
  have e := SFT.comp_an (X.map (step a i)) (X.map (Cube.stop a)) s
  rw [← X.map_comp, show step a i ≫ Cube.stop a = Cube.stop (more a i)
    from Subsingleton.elim ..] at e
  exact (DFunLike.congr_fun e x).symm

include h
theorem in_leg (a : Cube ι) (y : (X.obj Cube.empty).pt s) :
    y ∈ range (leg X s a) ↔ ∀ i ∈ a.unop, y.val.support ∈ (D i).support := by
  have he := h.closed (Cube.stop a)
  have e := (X.map (Cube.stop a)).hom.support_ker
  rw [(X.map (Cube.stop a)).hom.isClosedMap.isClosed_range.closure_eq,h.ker_stop] at e
  rw [leg,SFT.Hom.range_an,SFT.mem_anSet,← e]
  change y.val.support ∈ (⨆ i : a.unop, D i).support ↔ _
  simp only [Scheme.IdealSheafData.support_iSup,TopologicalSpace.Closeds.mem_iInf,
    Subtype.forall]

theorem in_edge (a : Cube ι) (i : ι) (x : (X.obj a).pt s) :
    x ∈ range (edge X s a i) ↔ (leg X s a x).val.support ∈ (D i).support := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [leg_edge]
    exact (in_leg h s (more a i) _).mp (mem_range_self v) i (Finset.mem_insert_self ..)
  · intro hi
    have e := (in_leg h s a _).mp (mem_range_self x)
    obtain ⟨v,hv⟩ := (in_leg h s (more a i) _).mpr (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi
      · exact e _ hj)
    have he := h.closed (Cube.stop a)
    exact ⟨v,((X.map (Cube.stop a)).isEmbedding_an s).injective
      ((leg_edge s a i v).trans hv)⟩

include hs

theorem retract_face (a : Cube ι) (i : ι) (z : (X.obj (more a i)).pt s) :
    ∃ (U : Opens ((X.obj a).pt s)) (_ : edge X s a i z ∈ U)
      (r : (X.obj a).pt s → (X.obj (more a i)).pt s),
      HolOn r U ∧ (∀ v, edge X s a i v ∈ U → r (edge X s a i v) = v) ∧
      ∀ j w, edge X s a j w ∈ U →
        r (edge X s a j w) ∈ range (edge X s (more a i) j) := by
  let b := more a i
  let g := leg X s a
  let f := leg X s b
  have cl := h.closed (Cube.stop b)
  have sa := h.smooth hs a
  have sb := h.smooth hs b
  have sx := hs.smooth
  have ef : HolEmbedding f := (X.map (Cube.stop b)).hom.holEmbedding_an (X.map (Cube.stop b)).over
  have hg : ∀ v, HolAt g v := (X.map (Cube.stop a)).hom.regAt_an (X.map (Cube.stop a)).over
  have hi := (in_edge h s a i _).mp (mem_range_self z)
  obtain ⟨p,hp⟩ := local_projection hs (g (edge X s a i z)) i hi
  obtain ⟨U,hu,H⟩ := TopSite.exists_open_forall
    ((hg (edge X s a i z)).continuousAt.eventually hp)
  have : Nonempty ((X.obj b).pt s) := ⟨z⟩
  let r := Function.invFun f ∘ p ∘ g
  have eq (v) (hv : v ∈ U) : f (r v) = p (g v) := by
    apply Function.invFun_eq
    apply (in_leg h s b _).mpr
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (H v hv).2.2.1
    · exact (H v hv).2.2.2 j ((in_leg h s a _).mp (mem_range_self v) j hj)
  refine ⟨U,hu,r,fun v hv => ?_,fun v hv => ?_,fun j w hw => ?_⟩
  · apply ef.regAt_comp_iff.mp
    apply ((H v hv).1.comp (hg v)).congr
    exact (U.isOpen.eventually_mem hv).mono fun y hy => (eq y hy).symm
  · apply ef.injective
    exact (eq _ hv).trans (((H _ hv).2.1 ((in_edge h s a i _).mp
      (mem_range_self v))).trans (leg_edge s a i v))
  · apply (in_edge h s b j _).mpr
    change (f (r _)).val.support ∈ _
    rw [eq _ hw]
    exact (H _ hw).2.2.2 j ((in_edge h s a j _).mp (mem_range_self w))

#print axioms retract_face
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
