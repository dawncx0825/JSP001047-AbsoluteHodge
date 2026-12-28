module
public import Bridge.CuspPowerDensity

/-! A single exponent works simultaneously on all of the compact
ambient space, without any smoothness of the zero locus. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Filter Topology Set
set_option maxHeartbeats 2500000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]
    (τ : KForm X) (α : Form X) (P : LogPole X)

theorem density_power (hp : HasEquation P.r)
    (hv : ∀ y, P.r y = 0 → α.ZeroAt y) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ 0 < N ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      ∀ y, P.r y ≤ u^N → BoundedAt τ α u y := by
  let S : ℕ → Set X := fun n => {y | ∀ u : ℝ, 0 < u → u ≤ 1/(n+2:ℝ) →
    P.r y ≤ u^(n+1) → BoundedAt τ α u y}
  have sm (n : ℕ) {u : ℝ} (p : 0 < u) (q : u ≤ 1/(n+2:ℝ)) : u ≤ 1 :=
    q.trans ((div_le_iff₀ (by positivity)).mpr (by simp; linarith [(Nat.cast_nonneg (α := ℝ) n)]))
  have mono : Monotone (fun n => interior (S n)) := by
    intro i j le
    refine interior_mono (fun y hy u p q h => ?_)
    have l : u ≤ 1/(i+2:ℝ) := q.trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast le : (i:ℝ) ≤ j) _))
    exact hy _ p l (h.trans (pow_le_pow_of_le_one p.le (sm j p q) (Nat.succ_le_succ le)))
  have cover : (univ : Set X) ⊆ ⋃ n, interior (S n) := by
    intro x _
    obtain ⟨N,δ,pδ,Q⟩ : ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ y in 𝓝 x,
        ∀ u : ℝ, 0 < u → u ≤ δ → P.r y ≤ u^N → BoundedAt τ α u y := by
      by_cases h : P.r x = 0
      · exact density_power_at τ α P hp hv x h
      have p := (P.nn x).lt_of_ne (Ne.symm h)
      refine ⟨1,P.r x/2,half_pos p,?_⟩
      filter_upwards [P.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self p))]
        with y hy
      intro u _ hu q
      rw [pow_one] at q
      exact False.elim (hy.not_ge (q.trans hu))
    obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
    let n := max m N
    have d : 1/(n+2:ℝ) ≤ δ := by
      rw [div_le_iff₀ (by positivity),mul_comm]
      apply (div_le_iff₀ pδ).mp
      exact hm.le.trans ((show (m:ℝ) ≤ n by exact_mod_cast le_max_left m N).trans
        (le_add_of_nonneg_right (by norm_num)))
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Q] with y hy
    intro u pu hu h
    exact hy u pu (hu.trans d) (h.trans (pow_le_pow_of_le_one pu.le (sm n pu hu)
      ((le_max_right m N).trans (Nat.le_succ n))))
  obtain ⟨n,H⟩ := isCompact_univ.elim_directed_cover (fun n => interior (S n))
    (fun _ => isOpen_interior) cover mono.directed_le
  exact ⟨n+1,1/(n+2:ℝ),by positivity,Nat.succ_pos _,fun u pu hu y =>
    (show y ∈ S n from interior_subset (H (mem_univ y))) u pu hu⟩

#print axioms density_power
end AbsoluteHodge.Bridge.Disk.Shore
