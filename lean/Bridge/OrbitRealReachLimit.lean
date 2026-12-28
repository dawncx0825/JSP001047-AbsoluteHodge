module
public import Bridge.OrbitRealReachSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits
public import OAI.NumberTheory.Transcendence.IteratedPeriods.NilpotentOrbitLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates

/-! Limit MHS with the specified parameter. The projector argument is adapted from OpenAI/math, IteratedPeriods/PeriodDiskLimitProof.lean, lines 33–57. We need only a single orbit and use RayControl.assemblyStep directly. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

open IteratedPeriods.Monodromy MumfordTate.Spec
open IteratedPeriods
open scoped Matrix.Norms.Operator ComplexOrder
variable {n : Type} [DecidableEq n] [Fintype n]
    {B : Pairing n} {m : ℤ} {T : Mat n} {F : Fil n} {f : ℂ → Fil n} {r c : ℝ}

private theorem projector {α : Type} {l : Filter α} {a : α → Fil n}
    (h : ConvergesByGauges l a F) (hp : B.Positive F) (p : ℤ) :
    Tendsto (fun t => B.P (a t) p) l (𝓝 (B.P F p)) := by
  have ti : Tendsto (fun g : Mat n => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using! (mat_inv_analytic (isUnit_one (M := Mat n))).continuousAt.tendsto
  have cont : Tendsto (fun g : Mat n => g * B.P F p * g⁻¹) (𝓝 1) (𝓝 (B.P F p)) := by
    simpa using (tendsto_id.mul_const (B.P F p)).mul ti
  intro U hu
  obtain ⟨g,tg,e⟩ := h
  change ∀ᶠ t in l, B.P (a t) p ∈ U
  filter_upwards [e,tg.eventually (hp.near_isom (cont hu))] with t et ht
  obtain ⟨b,hb,iso,eq⟩ := ht
  rw [et, ← eq, ← mul_one (B.P _ _), ← mat_mul_inv iso.isUnit,
    ← mul_assoc, hp.P_push iso]
  exact hb

private theorem antipodal (u : UniformPeriodBound B m T c) (h : IsPolarizedPeriodDisk B m T r f)
    (z : ℂ) (hz : r + c < z.im) :
    Antipodal B m (monodromyShift (logarithm T) z (limitFlag T f)) := by
  have hp := (u.orbit_bounds h z hz).1
  apply Antipodal.of_projector_limit hp (projector (h.hasUntwistedLimit.shift z) hp)
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (max r z.im))] with w hw
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hw
  exact (h.pure w h₁).push_exp h.isSkew_logarithm (entrywiseConj_eq_of_rational h.isRationalPoint_logarithm) _ (u.shifted_positive h z hz w h₂.le)

theorem actual_limit (h : IsPolarizedPeriodDisk B m T r f) (g : IsNilpotent (T - 1)) :
    ∃ M, SchwarzBounds.Limit m T f M := by
  obtain ⟨c,u⟩ := exists_uniformPeriodBound B m h.quasiUnipotent
  have h1 : IsUnipotentCover T 1 := ⟨one_pos,by rwa [pow_one]⟩
  obtain ⟨low,ext⟩ := h.extend_limitFlag h1
  have orb : SingleOrbit B m (logarithm T) (limitFlag T f) (r+c) := by
    refine SingleOrbit.of (logarithm_nil _) h.isSkew_logarithm h.isRationalPoint_logarithm low ?_
    intro y hy
    exact antipodal u h (y*Complex.I) (by simpa)
  obtain ⟨M,mF,mW⟩ := orb.mhs RayControl.assemblyStep
  exact ⟨M,g,fun j => congrFun mW j,mF.symm ▸ ext⟩

end AbsoluteHodge.Bridge.Disk.Shore
