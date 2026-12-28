module
public import Bridge.CuspSNCWindow
public import Bridge.CuspPowerDetector
public import Bridge.CuspLocalPower

/-! Near the pole at least one active coordinate is small, with a
uniform power modulus on a neighborhood of any chosen point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic
open Set Filter Metric Topology
open scoped ContDiff
set_option maxHeartbeats 2900000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] (P : LogPole X)
    {I : Type} [Fintype I] {n : ℕ} (e : Chart X (Block I n))

theorem small_axis (hp : HasEquation P.r)
    (ha : ∀ x ∈ e.source, P.r x = 0 → ∃ i, (e x).1 i = 0)
    {x : X} (he : x ∈ e.source) (hx : P.r x = 0) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ u : ℝ, 0 < u → u ≤ δ →
      P.r y ≤ u^N → ∃ i, ‖(e y).1 i‖ < u := by
  obtain ⟨f,hf⟩ := hp x hx
  have ht := e.map_source he
  have h' := hf
  rw [← e.left_inv he] at h'
  have H := (e.symm.continuousAt ht).eventually h'
  have hd : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ (f ∘ e.symm) z := by
    filter_upwards [e.open_target.eventually_mem ht,H] with z hz h
    exact (h.1.comp (e.symm_regAt hz)).analyticAt.differentiableAt
  have h0 : (f ∘ e.symm) (e x) = 0 := by
    rw [Function.comp_apply,e.left_inv he]
    exact hf.self_of_nhds.2.1.mpr hx
  obtain ⟨N,hN⟩ := local_power hd h0
  obtain ⟨d,pd,sub⟩ := Metric.mem_nhds_iff.mp
    ((e.open_target.eventually_mem ht).and H)
  refine ⟨(2*N)*4,min (1/2) (d/2),by positivity,?_⟩
  filter_upwards [e.open_source.eventually_mem he,hf,(e.continuousAt he).eventually hN,
    (e.continuousAt he).eventually (ball_mem_nhds (e x) (half_pos pd))] with y hy fy qy cy
  intro u pu ud hu
  obtain ⟨a,b⟩ := le_min_iff.mp ud
  have uu : u^2 < u := by nlinarith
  have eq : ‖(f ∘ e.symm) (e y)‖^4 ≤ ((u^2)^N)^4 := by
    rw [Function.comp_apply,e.left_inv hy,← pow_mul u 2 N,← pow_mul u (2*N) 4]
    exact fy.2.2.trans hu
  obtain ⟨z,hz,hz'⟩ := qy (u^2) (by positivity) (uu.le.trans a)
    (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) eq)
  obtain ⟨tz,_,ez,_⟩ := sub (show z ∈ ball (e x) d from mem_ball.mpr
    ((dist_triangle z (e y) (e x)).trans_lt (by linarith [mem_ball.mp cy])))
  obtain ⟨i,hi⟩ := ha _ (e.map_target tz) (ez.mp hz')
  rw [e.right_inv tz] at hi
  refine ⟨i,?_⟩
  have l := dist_le_pi_dist z.1 (e y).1 i
  rw [hi,dist_zero_left] at l
  exact l.trans_lt ((show dist z.1 (e y).1 ≤ dist z (e y) by
    rw [Prod.dist_eq];exact le_max_left _ _).trans_lt (hz.trans_lt uu))

#print axioms small_axis
end AbsoluteHodge.Bridge.Disk.Shore.SNC
