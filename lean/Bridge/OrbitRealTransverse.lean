module
public import Bridge.OrbitRealIntersection
public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI

/-! An algebraic Cartesian square with smooth zero-dimensional
intersection supplies the transverse test. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.FiniteSupport
open Set AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti Analytic

theorem finite_zero_dim {X : Type} [TopologicalSpace X] [Plots X]
    [CompactSpace X] (h : PureDim X 0) : Finite X := by
  have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr fun x => by
    obtain ⟨e,hx⟩ := h x
    have eq : ({x} : Set X) = e.source := by
      refine Subset.antisymm (singleton_subset_iff.mpr hx) fun y hy => ?_
      exact e.injOn hy hx (Subsingleton.elim ..)
    rw [eq]
    exact e.open_source
  exact finite_of_compact_of_discrete

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [AnRegular] [Poincare]
    {Y Z W P : SFT S} [Smooth Y.π] [Smooth Z.π] [Smooth W.π] [Smooth P.π]
    [IsProper Z.π]
    {d : ℕ} {n : ℤ}

theorem algebraic (s : S.pt ℂ) [Nonempty (P.pt s)]
    (i j : Z ⟶ Y) (k : W ⟶ Y) (u : P ⟶ Z) (v : P ⟶ W)
    [IsClosedImmersion k.hom] [IsClosedImmersion u.hom]
    (pb : IsPullback u v i k)
    (miss : Disjoint (range j.hom) (range k.hom))
    (dy : ∀ x, Y.π.rdim x = d + d)
    (dz : ∀ x, Z.π.rdim x = d) (dw : ∀ x, W.π.rdim x = d)
    (dp : ∀ x, P.π.rdim x = 0)
    (e : n = 2*(d:ℤ)) :
    ∃ a : cohom ℚ (Y.pt s) n, pullH ℚ (i.an s) n a ≠ pullH ℚ (j.an s) n a := by
  have H : SFT.ThomPair k k.offImm d :=
    ⟨k.truePair_offImm,inferInstance,inferInstance,fun x => by rw [dy,dw]⟩
  have H' : SFT.ThomPair u u.offImm d :=
    ⟨u.truePair_offImm,inferInstance,inferInstance,fun x => by rw [dz,dp,zero_add]⟩
  have : IsProper P.π := by rw [← u.over]; infer_instance
  have : CompactSpace (P.pt s) := P.π.compactSpace_an s
  have : CompactSpace (Z.pt s) := Z.π.compactSpace_an s
  have hd : PureDim (Z.pt s) d := fun y => dz _ ▸ Z.π.hasDim_an y
  have hp : PureDim (P.pt s) 0 := fun y => dp _ ▸ P.π.hasDim_an y
  have := finite_zero_dim hp
  refine separates (Z.bettiRegular s) hd e (finite_range (u.an s))
    (range_nonempty _) (H.pureSupport s) (H'.transverse_an H s pb) ?_
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  have eq : k.hom y.val.support = j.hom x.val.support :=
    congrArg (fun z : Y.pt s => z.val.support) h
  exact disjoint_left.mp miss (mem_range_self _) ⟨_,eq⟩

end AbsoluteHodge.Bridge.Disk.FiniteSupport
