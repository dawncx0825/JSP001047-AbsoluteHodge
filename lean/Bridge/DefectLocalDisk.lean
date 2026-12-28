module
public import Bridge.DefectDiskInput

/-! Connect each nearby point by a chart line with a disk of uniform radius.
The parameter of the endpoint tends to zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Topology Filter Metric

theorem local_disks {σ A : Type} [Fintype σ] [TopologicalSpace A] {f : A → σ → ℂ}
    (hf : IsLocalHomeomorph f) (x : A) :
    ∃ r : A → ℝ, Tendsto r (𝓝 x) (𝓝 0) ∧ ∀ᶠ y in 𝓝 x,
    ∃ (h0 : 0 ≤ r y) (h1 : r y ≤ 1) (a : diskThree → A) (v : σ → ℂ),
      Continuous a ∧ a disk0 = x ∧ a (diskAt _ h0 h1) = y ∧
      ∀ t : diskThree, f (a t) = f x + t.val • v := by
  obtain ⟨e,hx,he⟩ := hf x
  subst f
  obtain ⟨R,hR,hs⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hx)
  let c := R/4
  have hc : 0 < c := by unfold c; positivity
  let r : A → ℝ := fun y => ‖e y - e x‖/c
  have hr : Tendsto r (𝓝 x) (𝓝 0) := by
    have h : ContinuousAt r x := ((e.continuousAt hx).sub continuousAt_const).norm.div_const _
    simpa [r] using h.tendsto
  refine ⟨r,hr,?_⟩
  filter_upwards [e.open_source.mem_nhds hx,hr.eventually (gt_mem_nhds zero_lt_one)] with y hy hr'
  let z := e y - e x
  let v := (r y : ℂ)⁻¹ • z
  have h0 : 0 ≤ r y := div_nonneg (norm_nonneg _) hc.le
  have h1 : r y ≤ 1 := le_of_lt hr'
  have hv : ‖v‖ ≤ c ∧ (r y : ℂ) • v = z := by
    by_cases hz : z = 0
    · simp [v,hz,hc.le]
    have hp : 0 < r y := div_pos (norm_pos_iff.mpr hz) hc
    refine ⟨?_,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') z⟩
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h0,
      inv_mul_le_iff₀ hp,show r y = ‖z‖ / c from rfl,div_mul_cancel₀ _ hc.ne']
  let b : diskThree → σ → ℂ := fun t => e x + t.val • v
  have hb : Continuous b := by unfold b; fun_prop
  have ht (t : diskThree) : b t ∈ e.target := by
    apply hs
    have tn := t.property
    rw [mem_ball,dist_zero_right] at tn
    rw [mem_ball,dist_eq_norm]
    change ‖e x + _ - e x‖ < R
    rw [add_sub_cancel_left,norm_smul]
    refine (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans_lt ?_
    exact (mul_lt_mul_of_pos_right tn hc).trans (by unfold c; linarith)
  refine ⟨h0,h1,e.symm ∘ b,v,e.continuousOn_symm.comp_continuous hb ht,?_,?_,
    fun t => e.right_inv (ht t)⟩
  · simp [b,disk0,e.left_inv hx]
  · change e.symm (e x + (r y : ℂ) • v) = y
    rw [hv.2,show z = e y - e x from rfl,add_sub_cancel,e.left_inv hy]

end AbsoluteHodge.Bridge.Disk
