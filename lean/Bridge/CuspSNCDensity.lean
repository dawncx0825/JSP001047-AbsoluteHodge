module
public import Bridge.CuspEnergyCompact
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A uniform smallness test for arbitrary families of forms using
only their chart coefficients. No derivative of the family enters
the bound. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module Filter Topology Set Metric
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 3200000
variable {X : Type} [TopologicalSpace X] [Plots X] (τ : KForm X)
    {n : ℕ} (e : Chart X (Cn n)) (b : Basis (Fin (finrank ℝ (Cn n))) ℝ (Cn n))

theorem density_lip {x : X} (hx : x ∈ e.source) :
    ∃ (L d : ℝ), 0 ≤ L ∧ 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ a : Form X,
      ‖a.eval e.symm (e y)‖ ≤ d →
      ‖localDensity τ a e b (e y)‖ ≤ L * ‖a.eval e.symm (e y)‖ := by
  let G := fun z : Cn n × Ext (Cn n) => density (τ.form.eval e.symm z.1) b z.2 z.2
  have hx' := e.map_source hx
  have hs : ContDiffOn ℝ ∞ G (Prod.fst ⁻¹' e.target) :=
    density_smooth ((smooth_chart e τ.form).comp contDiffOn_fst (fun _ h => h))
      (fun z hz => τ.positive e hz) b contDiffOn_snd contDiffOn_snd
  have hg : ContDiffAt ℝ 1 G (e x,0) :=
    (hs.contDiffAt ((e.open_target.preimage continuous_fst).mem_nhds hx')).of_le (by simp)
  obtain ⟨L,t,ht,H⟩ := hg.exists_lipschitzOnWith
  obtain ⟨d,pd,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  refine ⟨L,d,L.coe_nonneg,pd,?_⟩
  filter_upwards [(e.continuousAt hx).eventually (closedBall_mem_nhds (e x) pd)] with y hy
  intro a ha
  let v := a.eval e.symm (e y)
  have h (v : Ext (Cn n)) (hv : ‖v‖ ≤ d) : (e y,v) ∈ t := by
    apply sub
    rw [mem_closedBall,Prod.dist_eq,dist_zero_right,max_le_iff]
    exact ⟨hy,hv⟩
  have H' := H.dist_le_mul _ (h v ha) _ (h 0 (by simpa using pd.le))
  have e0 : G (e y,0) = 0 := by simp [G]
  rw [e0,dist_zero_right,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] at H'
  exact H'

theorem density_near_zero (hb : Paired b) {x : X} (hx : x ∈ e.source) {C : ℝ} (pC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ a : Form X, ‖a.eval e.symm (e y)‖ ≤ u^2*C → BoundedAt τ a u y := by
  obtain ⟨L,d,pL,pd,h⟩ := density_lip τ e b hx
  let V := (localDensity τ 1 e b (e x)).re / 2
  have vol : 0 < (localDensity τ 1 e b (e x)).re := (volumeDensity_pos τ e b hb (e.map_source hx)).1
  have pV : 0 < V := half_pos vol
  have c : ContinuousAt (fun z => (localDensity τ 1 e b z).re) (e x) :=
    Complex.continuous_re.continuousAt.comp
      ((localDensity_continuous τ 1 e b).continuousAt (e.open_target.mem_nhds (e.map_source hx)))
  refine ⟨min 1 (min (d/(C+1)) (V/(L*C+1))),by positivity,?_⟩
  filter_upwards [h,e.open_source.eventually_mem hx,
    (e.continuousAt hx).eventually (c.eventually (lt_mem_nhds (half_lt_self vol)))] with y hy ey cy
  intro u pu q a ha
  obtain ⟨u1,u2,u3⟩ : u ≤ 1 ∧ u ≤ d/(C+1) ∧ u ≤ V/(L*C+1) := by
    simpa only [le_min_iff] using q
  have z : ‖a.eval e.symm (e y)‖ ≤ d :=
    ha.trans ((mul_le_mul_of_nonneg_right (show u^2 ≤ u by nlinarith) pC).trans
      (by nlinarith [(le_div_iff₀ (by positivity : 0 < C+1)).mp u2]))
  refine ⟨n,e,b,hb,ey,?_,?_⟩
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    apply (Complex.re_le_norm _).trans ((hy _ z).trans ?_)
    apply (mul_le_mul_of_nonneg_left ha pL).trans
    have r : u * (L*C) ≤ V := by
      nlinarith [(le_div_iff₀ (by positivity : 0 < L*C+1)).mp u3]
    rw [show L * (u^2*C) = u * (u * (L*C)) by ring]
    exact mul_le_mul_of_nonneg_left (r.trans cy.le) pu.le
  · have hα := (localDensity_nonneg τ a e b hb (e.map_source ey)).2
    have h₁ := (localDensity_nonneg τ 1 e b hb (e.map_source ey)).2
    simp only [Complex.zero_im] at hα h₁
    rw [← hα,Complex.mul_im,← h₁,Complex.ofReal_im,mul_zero,zero_mul,zero_add]

#print axioms density_near_zero
end AbsoluteHodge.Bridge.Disk.Shore.SNC
