module
public import Bridge.SharpSweep
import Mathlib.Analysis.Convex.Contractible

/-! The support comparison of OpenAI/math MonoTamePL, generalized
from an absolute Farm to an analytic packet over coefficient space. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Function
open OAI.NumberTheory.Transcendence.MumfordTate.M.Pencil
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
  {ι : Type} (G : VanPacket X (Arc.Space ι)) (s : ι → ℂ) {U : Set X}

theorem packet_open (p : C(U,Z)) (hp : IsHomeomorph (fun x : U => (p x,(G.f x).1)))
    (n : ℤ) : Bijective (pullH ℚ (subMap (G.fst s) (mapsTo_preimage _ U)) n) := by
  let f : C(U,Arc.Space ι) := G.f.comp (subVal _)
  let e : (G.fst s ⁻¹' U) ≃ₜ PB f s := {
    toFun x := ⟨(⟨x.1.1.1,x.2⟩,x.1.1.2),x.1.2⟩
    invFun x := ⟨⟨(x.1.1.1,x.1.2),x.2⟩,x.1.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  apply (Bijective.of_comp_iff _
    (pullH_bijective_triv ℚ p (hp.homeomorph _) (fun _ => rfl) n)).mp
  rw [← LinearMap.coe_comp, ← pullH_comp]
  apply pullH_bijective
  have hpb := homeo_PB (p := p) f.continuous hp s
  exact hpb.comp e.isHomeomorph

theorem packet_support (op : IsOpen U) (mov : ∀ x ∉ U, CanMove G.f U x)
    (n : ℤ) : Bijective (subPull ℚ (G.fst s) (mapsTo_preimage _ U) n) := by
  have := G.sep
  let k := G.fst s
  let g := G.pr s
  have bij := CanMove.bijective_res ℚ g (G.pr_proper s) (.space 0)
    (op.preimage k.continuous)
    (fun x hx => (mov (k x) hx).pullback_subtype (line s).continuous) n
  apply (Bijective.of_comp_iff' bij _).mp
  rw [Support.res,← LinearMap.coe_comp,subPull_comp]
  exact Support.bijective_of_range ℚ _ _ _
    ((G.fst_embedding s).comp .subtypeVal) (G.fst_range_fiber s 0) rfl
    (CanMove.bijective_res ℚ G.f G.proper (.space _) op mov n)

theorem packet_sharp (op : IsOpen U) (mov : ∀ x ∉ U, CanMove G.f U x)
    (p : C(U,Z)) (hp : IsHomeomorph (fun x : U => (p x,(G.f x).1)))
    (conn : IsPathConnected G.good) {d : ℕ} {N : Set (G.PB s)}
    (pl : IsPencil d G.f G.good s N) : G.SharpPencil s d N where
  toIsPencil := pl
  total := (Support.bijective_pull_iff ℚ _ _ (packet_support G s op mov)).mpr
    (packet_open G s p hp)
  joined := isPathConnected_iff_pathConnectedSpace.mp conn

#print axioms packet_open
#print axioms packet_support
#print axioms packet_sharp
end AbsoluteHodge.Bridge.Affine.Pencil
