module
public import Bridge.AffinePointed
import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-! Analytic components of a smooth complex scheme, with joint detection
as in Geo.Betti.PurePieces. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

open TopologicalSpace
variable (X : SchFT ℂ) [Smooth X.π] (s : (Sp ℂ).pt ℂ)

theorem joint_components :
    ∃ (I : Type) (_ : Fintype I) (Y : I → Type) (_ : ∀ i, TopologicalSpace (Y i))
      (f : ∀ i, C(Y i, X.pt s)), (∀ i, ConnectedSpace (Y i)) ∧
        ∀ m : ℤ, Function.Injective (fun x i => pullH ℚ (f i) m x) := by
  let I := irreducibleComponents X.X
  have : Finite I := NoetherianSpace.finite_irreducibleComponents
  let U (i : I) : X.X.Opens := ⟨_,(X.π.isClopen_component_of_smooth i.property).isOpen⟩
  let A (i : I) := X.openSub (U i)
  let j (i : I) : A i ⟶ X := X.openImm (U i)
  refine ⟨I,Fintype.ofFinite _,fun i => (A i).pt s,fun _ => inferInstance,
    fun i => (j i).an s,fun i => ?_,fun m => ?_⟩
  · apply ((A i).connected_complex_pt_iff s).mpr
    exact isConnected_iff_connectedSpace.mp i.property.1.isConnected
  have r (i : I) (x : X.pt s) : x ∈ Set.range ((j i).an s) ↔ x.val.support ∈ i.val := by
    rw [show ⇑((j i).an s) = (j i).pt by rfl, SFT.Hom.mem_range_analytic_pt]
    change _ ∈ Set.range (U i).ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl
  refine (bijective_pull_H_of_sigma ℚ (fun i => (j i).an s)
    ⟨continuous_sigma_iff.mpr fun i => ((j i).an s).continuous,
     isOpenMap_sigma.mpr fun i => ((j i).isOpenEmbedding_pt s).isOpenMap, ?_, ?_⟩ m).injective
  · rintro ⟨i,x⟩ ⟨k,y⟩ hxy
    obtain rfl : i = k := Subtype.ext
      ((Scheme.connectedComponent_eq X.π.isDomain_os i.property ((r i _).mp ⟨x,hxy⟩)).symm.trans
        (Scheme.connectedComponent_eq X.π.isDomain_os k.property ((r k _).mp ⟨y,rfl⟩)))
    exact congrArg _ (((j i).isOpenEmbedding_pt s).injective hxy)
  · intro x
    obtain ⟨y,he⟩ := (r ⟨_,irreducibleComponent_mem_irreducibleComponents x.val.support⟩ x).mpr
      mem_irreducibleComponent
    exact ⟨⟨_,y⟩,he⟩

#print axioms joint_components
end AbsoluteHodge.Bridge.Affine

