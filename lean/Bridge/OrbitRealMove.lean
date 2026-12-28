module
public import Bridge.OrbitRealLines

/-! Simultaneous transport of all loops when finitely many punctures
move. The auxiliary section is included as one more moving point.
The map need only carry the complement into the complement. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology

variable {ι : Type} [Fintype ι] {r : ℝ} {c d e : ι → ℂ}

def Separate (c : ι → ℂ) (r : ℝ) : Prop :=
  ∀ i j, i ≠ j → 8*r < dist (c i) (c j)

def Close (c d : ι → ℂ) (r : ℝ) : Prop :=
  ∀ i, dist (d i) (c i) < r

theorem separate_exists (h : Function.Injective c) : ∃ r : ℝ, 0 < r ∧ Separate c r := by
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, Separate c r := by
    unfold Separate
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have hd : 0 < dist (c i) (c j) := dist_pos.mpr (h.ne hij)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < dist (c i) (c j)/8 by positivity))] with r hr _
    change r < dist (c i) (c j) / 8 at hr
    linarith
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and hs).exists

def movePoints (c d e : ι → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  z + ∑ i, max 0 (min 1 (2 - dist z (c i) / r)) • (e i - d i)

theorem movePoints_cont {T : Type} [TopologicalSpace T] {f : T → ι → ℂ} {z : T → ℂ}
    (hf : ∀ i, Continuous fun t => f t i) (hz : Continuous z) :
    Continuous fun t => movePoints c d (f t) r (z t) := by
  unfold movePoints
  apply hz.add
  exact continuous_finsetSum _ fun i _ => by have := hf i;fun_prop

theorem movePoints_self (c d : ι → ℂ) (r : ℝ) (z : ℂ) : movePoints c d d r z = z := by
  simp [movePoints]

theorem movePoints_near (hr : 0 < r) (hs : Separate c r) {i : ι} {z : ℂ}
    (hz : dist z (c i) ≤ 2*r) :
    movePoints c d e r z = z + max 0 (min 1 (2 - dist z (c i) / r)) • (e i - d i) := by
  unfold movePoints
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    have hj : 2 ≤ dist z (c j) / r := (le_div_iff₀ hr).mpr (by
      linarith [hs j i hji,dist_triangle_left (c j) (c i) z,dist_comm z (c i)])
    rw [max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr hj)),zero_smul]
  · simp

theorem movePoints_exact (hr : 0 < r) (hs : Separate c r) {i : ι} {z : ℂ}
    (hz : dist z (c i) ≤ r) :
    movePoints c d e r z = z + (e i - d i) := by
  have hh : 1 ≤ 2 - dist z (c i) / r := by linarith [(div_le_one hr).mpr hz]
  rw [movePoints_near hr hs (show dist z (c i) ≤ 2*r by linarith), min_eq_left hh,
    max_eq_right zero_le_one,one_smul]

theorem movePoints_fixes (hr : 0 < r) (hs : Separate c r) (hd : Close c d r) (i : ι) :
    movePoints c d e r (d i) = e i := by
  rw [movePoints_exact hr hs (hd i).le]
  abel

theorem movePoints_avoids (hr : 0 < r) (hs : Separate c r) (hd : Close c d r)
    (he : Close c e r) {i : ι} {z : ℂ} (hz : z ≠ d i) :
    movePoints c d e r z ≠ e i := by
  intro h
  by_cases h0 : ∃ j, dist z (c j) ≤ 2*r
  · obtain ⟨j,hj⟩ := h0
    rw [movePoints_near hr hs hj] at h
    by_cases hji : j = i
    · subst j
      by_cases h1 : dist z (c i) ≤ r
      · rw [← movePoints_near hr hs hj,movePoints_exact hr hs h1] at h
        exact hz (by linear_combination (norm := abel) h)
      let p := max 0 (min 1 (2 - dist z (c i) / r))
      have hp : p ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
      have hz' : z = p • d i + (1-p) • e i := by
        rw [sub_smul,one_smul]
        change z + p • _ = _ at h
        rw [smul_sub] at h
        linear_combination (norm := abel) h
      have hm := convex_ball (c i) r (show d i ∈ Metric.ball _ _ from hd i)
        (show e i ∈ Metric.ball _ _ from he i) hp.1 (sub_nonneg.mpr hp.2) (by ring)
      exact h1 (show dist z (c i) < r from hz'.symm ▸ hm).le
    · let p := max 0 (min 1 (2 - dist z (c j) / r))
      have hp : ‖p‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)];exact max_le zero_le_one (min_le_left ..)
      have hm : dist (e i) z ≤ dist (e j) (d j) := by
        rw [← h,dist_eq_norm,add_sub_cancel_left,norm_smul,dist_eq_norm (e j) (d j)]
        exact mul_le_of_le_one_left (norm_nonneg (e j - d j)) hp
      linarith [hs i j (Ne.symm hji),hd j,he j,he i,
        dist_triangle4 (c i) (e i) z (c j),dist_triangle_right (e j) (d j) (c j),
        dist_comm (c i) (e i)]
  · push Not at h0
    have eq (j : ι) : max 0 (min 1 (2 - dist z (c j) / r)) = (0:ℝ) := by
      apply max_eq_left
      exact (min_le_right ..).trans (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (h0 j).le))
    simp only [movePoints,eq,zero_smul,Finset.sum_const_zero,add_zero] at h
    subst z
    linarith [h0 i,he i]

end AbsoluteHodge.Bridge.Disk
