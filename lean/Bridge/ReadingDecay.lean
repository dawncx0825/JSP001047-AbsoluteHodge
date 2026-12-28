module
public import Bridge.ReadingDegree
public import Bridge.OffDefect

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology CategoryTheory Opposite Finset
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [LinearOrder ι]
    (g : ι → Form X) (hg : ∀ i, (g i).HasDeg 0)

open Compact.Axis
variable [Fintype ι] [CManifold X] [CompactSpace X]
    (P : ι → LogPole X) {B : ι → Set X} (hp : ∀ i x, (P i).r x = 0 ↔ x ∈ B i)
    {n : ℤ} {k : ℕ} {γ : Cube ι → Form X} {α : Form X}

include hp in
theorem corrected_layer {K : Set X} (hc : IsCompact K) (dis : ∀ i, Disjoint K (B i))
    (supp : α.SupportedIn K) (near : Neighborhood B n k α γ) (pk : 0 < k) :
    ∀ᶠ R in 𝓝 (0 : ℝ), ∀ {ε : ℝ} (L : LogProfile R ε),
      α - d (mix (fun i => (P i).g L) (trunc k γ)) =
        -layer (fun i => (P i).g L) k γ := by
  filter_upwards [coeff_origin P hp hc dis supp,coeff_defect P hp near] with R o e ε L
  exact truncate_mix _ (fun i => (P i).g_degree L) pk γ α near.origin (o L)
    (fun a h t => e a h t L)

theorem absorb_power (j : ℤ) (hj : j ≤ -2) (C D : ℝ) {ε : ℝ} (pε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ E : ℝ, E ≤ D * (C/y)^(-j).toNat → y^(-j-1) * E < ε := by
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (D*C^(-j).toNat/ε)] with y py hy E e
  have p : 0 ≤ y^(-j-1) := (zpow_pos py _).le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left e p)
  have t : y^(-j-1) = y^(-j).toNat / y := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_sub₀ py.ne',zpow_one]
  rw [t,div_pow,show y^(-j).toNat / y * (D*(C^(-j).toNat / y^(-j).toNat)) =
    D*C^(-j).toNat / y by field_simp]
  rw [div_lt_iff₀ py]
  exact (div_lt_iff₀' pε).mp hy

theorem shrinking {b : ℝ} (pb : 0 < b) :
    Tendsto (fun y : ℝ => Real.exp (-b*y)) atTop (𝓝 0) :=
  by
    have q : Tendsto (fun y : ℝ => b*y) atTop atTop := tendsto_id.const_mul_atTop pb
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp q)

#print axioms corrected_layer
#print axioms absorb_power
#print axioms shrinking
end AbsoluteHodge.Bridge.Disk.Shore.Weights
