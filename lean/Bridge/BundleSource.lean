module
public import Bridge.BundleTest
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

variable (X : SchFT ℂ) [Smooth X.π] [IsAffine X.X]
  (s : (Sp ℂ).pt ℂ) [Nonempty (X.pt s)] {m : ℕ}

theorem connected_source (dim : ∀ x, X.π.rdim x = m) (pos : 0 < m) :
    ∃ (I : Type) (_ : Fintype I) (B : SchFT ℂ) (q : I → (B ⟶ X)),
      Smooth B.π ∧ IsAffine B.X ∧ (∀ x, m ≤ B.π.rdim x) ∧
      PathConnectedSpace (B.pt s) ∧ jointly (fun i => (q i).an s) (m:ℤ) := by
  obtain ⟨I,ft,Y,top,V,p,o,u,sm,af,big,co,base,off,inj⟩ := common_origin X s dim
  let C := connectedComponent o.val.support
  let U : V.X.Opens := ⟨C, by
    have h := irreducibleComponent_mem_irreducibleComponents o.val.support
    rw [show C = _ from Scheme.connectedComponent_eq V.π.isDomain_os h mem_irreducibleComponent]
    exact (Scheme.isClopen_component V.π.isDomain_os h).isOpen⟩
  let B := V.openSub U
  let j : B ⟶ V := V.openImm U
  have : ConnectedSpace B.X :=
    isConnected_iff_connectedSpace.mp (show _root_.IsConnected C from isConnected_connectedComponent)
  have bs : Smooth B.π := by rw [← j.over]; infer_instance
  have r : Set.range j.hom = C := U.range_ι
  have : IsClosedImmersion j.hom :=
    .of_isPreimmersion _ (r.symm ▸ (show IsClosed C from isClosed_connectedComponent))
  have lift (i) : ∃ v : C(Y i,B.pt s), (j.an s).comp v = u i := by
    have mem t : u i t ∈ Set.range j.pt := by
      rw [j.mem_range_analytic_pt,r]
      have h : Continuous (fun t => (u i t).1.support) :=
        Scheme.pt.continuous_support.comp (continuous_subtype_val.comp (u i).continuous)
      obtain ⟨z,hz⟩ := base i
      exact (isPreconnected_range h).subset_connectedComponent
        ⟨z,congrArg (fun x : V.pt s => x.val.support) hz⟩ ⟨t,rfl⟩
    choose g hg using mem
    have he : j.pt ∘ g = u i := funext hg
    have cont := (j.isOpenEmbedding_pt s).isInducing.continuous_iff (f := g) |>.mpr
      (he.symm ▸ (u i).continuous)
    exact ⟨⟨g,cont⟩,ContinuousMap.ext hg⟩
  choose v hv using lift
  refine ⟨I,ft,B,fun i => j ≫ p i,bs,isAffine_of_isAffineHom j.hom,?_,?_,?_⟩
  · intro x
    rw [← j.over,Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,zero_add]
    exact big _
  · have := Analytic.CManifold.lpc (B.pt s)
    rw [pathConnectedSpace_iff_connectedSpace]
    exact (B.connected_complex_pt_iff s).mpr inferInstance
  · refine test_joint (by omega) _ _ (inj m) v ?_ ?_
    · intro i
      rw [comp_an,ContinuousMap.comp_assoc,hv]
    · intro i k ne
      rw [comp_an,ContinuousMap.comp_assoc,hv]
      exact off i k ne

#print axioms connected_source
end AbsoluteHodge.Bridge.Affine

