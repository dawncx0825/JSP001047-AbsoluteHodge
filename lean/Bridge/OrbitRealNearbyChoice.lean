module
public import Bridge.OrbitRealNearbyTube
public import Bridge.OrbitRealNeighborhood
public import Bridge.OrbitRealCentralGate

/-! Actual Betti specialization along an ambient neighborhood and a
path from a nearby fiber to the ordinary marked fiber. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set Filter Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

theorem closed_finite [AnRegular] {Y : SchFT ℚ} {B : Set Y.X} (h : IsClosed B) :
    MVFinite (Y.anSet ratCx B) := by
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨B,h⟩ : TopologicalSpace.Closeds Y.X)
  have hr : range (Y.closedImm J).hom = B := by
    have e := Scheme.Hom.support_ker (Y.closedImm J).hom
    rw [Y.ker_closedImm, (Y.closedImm J).hom.isClosedMap.isClosed_range.closure_eq] at e
    exact e.symm.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  rw [← (Y.closedImm J).range_an_eq ratCx hr]
  exact ((Y.closedSub J).mvFinite ratCx).homeomorph
    ((Y.closedImm J).isEmbedding_an ratCx).toHomeomorph

theorem extend_special [AnRegular] [Tautness] {d : ℕ} (F : Front d) :
    Nonempty (Nearby.Extension F.special F.pad.r) :=
  Nearby.extension (F.pad.X.bettiRegular ratCx) (closed_regular F.pad.U.isOpen.isClosed_compl)
    (F.pad.X.mvFinite ratCx) (closed_finite F.pad.U.isOpen.isClosed_compl) _

variable [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} (P : O.D.Platform H)
    {c : Bubble O.σ} (E : Nearby.Extension F.special F.pad.r)

structure Passage (P : O.D.Platform H) (E : Nearby.Extension F.special F.pad.r)
    (c : Bubble O.σ) (z : ℂ) where
  good : z ∈ c.safe O.D.good
  near : ∀ x : O.D.family.Y (O.D.pick good), O.D.family.p.an ratCx x.val ∈ E.U
  walk : Path (O.D.pick good : O.D.family.good) (P.g P.t)

theorem passages (j : Arc.BoundaryJet c) (o : 1 ∈ c.safe O.D.good) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), Nonempty (Passage P E c z) := by
  have q := Centered.tube O.A j E.op (fun _ h => E.sub h)
  filter_upwards [O.D.punctured o,q.filter_mono nhdsWithin_le_nhds] with z hz h
  have : PathConnectedSpace O.D.family.good :=
    isPathConnected_iff_pathConnectedSpace.mp O.D.family.path_good
  exact ⟨hz,fun x => h _ (O.D.hit hz x),PathConnectedSpace.somePath _ _⟩

namespace Passage
variable {P E} {z : ℂ} (L : Passage P E c z)

def inclusion : C(O.D.family.Y (O.D.pick L.good),E.U) :=
  ⟨fun x => ⟨_,L.near x⟩,((O.D.family.p.an ratCx).continuous.comp
    continuous_subtype_val).subtype_mk _⟩

def restrict : F.Middle →ₗ[ℚ] cohom ℚ (O.D.family.Y (O.D.pick L.good)) F.pad.r :=
  pullH ℚ L.inclusion F.pad.r ∘ₗ E.map

def sp : F.Middle →ₗ[ℚ] Ordinary P :=
  pullH ℚ (O.D.family.packet.route L.walk) F.pad.r ∘ₗ L.restrict

theorem ambient (w : cohom ℚ (F.pad.X.pt ratCx) F.pad.r) :
    L.sp (pullH ℚ (subVal F.special) F.pad.r w) = pullH ℚ (immersion (P := P)) F.pad.r w := by
  rw [sp,restrict,LinearMap.comp_apply,LinearMap.comp_apply,E.amb,← pullH_comp_apply ℚ (subVal E.U) L.inclusion]
  have e : (subVal E.U).comp L.inclusion =
      (O.D.family.p.an ratCx).comp (subVal (O.D.family.Y (O.D.pick L.good))) := rfl
  rw [e,pullH_comp_apply ℚ (O.D.family.p.an ratCx) _ w,immersion,
    pullH_comp_apply ℚ (O.D.family.p.an ratCx) _ w]
  exact O.D.family.packet.pullH_route_total ℚ F.pad.r L.walk (pullH ℚ (O.D.family.p.an ratCx) _ w)

theorem specializes (h : Function.Injective L.restrict) : Specializes P L.sp :=
  ⟨(O.D.family.packet.bijective_pullH_route ℚ _ L.walk).injective.comp h,L.ambient⟩

end Passage
end AbsoluteHodge.Bridge.Disk.Layers.Front
