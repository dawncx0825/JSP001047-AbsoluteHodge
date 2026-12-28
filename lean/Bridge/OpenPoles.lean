module
public import Bridge.OpenMetric
public import Bridge.OffCurvature
public import Bridge.CuspPowerDetector
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative

/-! Actual poles for every individual boundary component, over any
base and at any complex point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Cartier
open AlgebraicGeometry CategoryTheory Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic Geo
set_option maxHeartbeats 1500000
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    [CompactSpace Y] [T2Space Y] {B : Set Y}

theorem pole (E : Equations B) :
    ∃ P : LogPole Y, HasEquation P.r ∧ ∀ y, P.r y = 0 ↔ y ∈ B := by
  obtain ⟨r,sm,nn,zero,loc⟩ := metric E
  obtain ⟨P,rfl⟩ := curvature_of_local r sm nn loc
  refine ⟨P,?_,zero⟩
  intro x hx
  obtain ⟨f,g,h⟩ := loc x
  obtain ⟨hf,hg,p,e⟩ := h.self_of_nhds
  have ex : f x = 0 := by
    rw [e,mul_eq_zero,or_iff_left p.ne',sq_eq_zero_iff,norm_eq_zero] at hx
    exact hx
  have cg : ContinuousAt g x := hg.re.continuousAt
  have q : ‖f x‖^2 < g x := by simpa [ex] using p
  refine ⟨f,?_⟩
  filter_upwards [h, (hf.continuousAt.norm.pow 2).eventually_lt cg q] with y hy a
  obtain ⟨hy,_,py,ey⟩ := hy
  refine ⟨hy,?_,?_⟩
  · rw [ey,mul_eq_zero,or_iff_left py.ne',sq_eq_zero_iff,norm_eq_zero]
  · rw [ey,show (4:ℕ)=2+2 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_left a.le (sq_nonneg _)

#print axioms pole
end AbsoluteHodge.Bridge.Disk.Shore.Cartier

namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic
open Disk.Shore
attribute [local instance] IsProjective.isProper
variable {A : Type} [CommRing A] (F : Fiber A) [CManifold (F.X.pt F.s)]

theorem all_component_poles :
    ∃ P : F.M.Label → LogPole (F.X.pt F.s), (∀ i, HasEquation (P i).r) ∧
      ∀ i z, (P i).r z = 0 ↔ z.val.support ∈ (F.M.D i).support := by
  have : IsProjective F.X.π := F.M.projective
  let := F.X.π.compactSpace_an F.s
  have one (i : F.M.Label) : ∃ P : LogPole (F.X.pt F.s), HasEquation P.r ∧
      ∀ z, P.r z = 0 ↔ z.val.support ∈ (F.M.D i).support := by
    obtain ⟨E⟩ := Cartier.equations F.X F.s (F.M.snc.isCartier i)
    exact Cartier.pole E
  choose P eq z using one
  exact ⟨P,eq,z⟩

#print axioms all_component_poles
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
