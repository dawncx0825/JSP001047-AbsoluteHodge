module
public import Bridge.SharpStrand
/-! Lift a projection into the ambient space to the closed family.
Only the set-theoretic incidence is required. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt
variable {W : Hall} {Y Z : SchFT W.A} {X B S : Type}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace S]
    {P : VanPacket X B} {g : C(S,P.good)} {l : C(S,W.Pt)}

theorem lift_cut (i : Y ⟶ Z) [IsClosedImmersion i.hom]
    (F : Disk.Projection P g l Z) (mem : ∀ q, (F.src q).support ∈ range i.hom) :
    ∃ D : Disk.Projection P g l Y, ∀ q, i.hom.pt (D.src q) = F.src q := by
  have hr (q : P.probe g) : F.src q ∈ range i.hom.pt := by
    let z : Z.pt (W.seat (l q.val.2)) := ⟨F.src q,F.square q⟩
    have hz : z ∈ range (i.an (W.seat (l q.val.2))) := by
      rw [SFT.Hom.range_an]
      exact mem q
    obtain ⟨x,hx⟩ := hz
    exact ⟨x.val,congrArg Subtype.val hx⟩
  choose f hf using hr
  have cf : Continuous f := i.hom.isEmbedding_pt.continuous_iff.mpr
    (F.src.continuous.congr fun q => (hf q).symm)
  refine ⟨⟨⟨f,cf⟩,fun q => ?_⟩,hf⟩
  change Y.π.pt (f q) = _
  rw [← i.over,pt_comp,hf,F.square]

theorem point_cut (i : Y ⟶ Z)
    (F : Disk.Projection P g l Z) (D : Disk.Projection P g l Y)
    (eq : ∀ q, i.hom.pt (D.src q) = F.src q) (t : S) :
    (i.an (W.seat (l t))).comp (D.atPoint t) = F.atPoint t :=
  ContinuousMap.ext fun y => Subtype.ext (eq (P.atFiber g t rfl y))

#print axioms lift_cut
#print axioms point_cut
end AbsoluteHodge.Bridge.Affine.Pencil
