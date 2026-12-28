module
public import Bridge.SharpCone
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
variable {W : Hall} {M : AffineCompactification W.A} {κ : Type} [Fintype κ]
    (d : Option κ → (ambient M).X.Raw)
open scoped unitInterval

def coneIncidence (G : VanPacket (cone W M d) (Arc.Space κ))
    (param : ∀ x, G.f x = x.val.2) : Incidence W M d G where
  proj := footprint d
  surj := cone_surjective d _
  embed b := by
    let f := (footprint (W := W) (M := M) d).comp (subVal (G.Y b))
    let g : (ambient M).pt (W.seat W.a) → (ambient M).pt (W.seat W.a) × Arc.Space κ :=
      fun z => (z,b.val)
    apply IsEmbedding.of_comp f.continuous (show Continuous g by unfold g; fun_prop)
    have e : g ∘ f = (Subtype.val : cone W M d → _) ∘ (Subtype.val : G.Y b → _) := by
      funext x
      exact Prod.ext rfl ((param x.val).symm.trans x.property).symm
    rw [e]
    exact .comp .subtypeVal .subtypeVal
  image b y := by
    constructor
    · rintro ⟨x,rfl⟩
      have eq : x.val.val.2 = b.val := (param x.val).symm.trans x.property
      change sectionValue (W := W) (ambient M) d b.val x.val.val.1.val = 0
      rw [← eq]
      exact x.val.property
    · intro hy
      let x : cone W M d := ⟨(y,b.val),hy⟩
      exact ⟨⟨x,param x⟩,rfl⟩

#print axioms coneIncidence
end AbsoluteHodge.Bridge.Affine.Pencil
