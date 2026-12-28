module
public import Bridge.IsolateWeight
/-! Uniform transversality for the adapted lifts and moving kernels.
Use quotient coordinates converging in the operator norm. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Module Submodule Filter Topology OAI.NumberTheory.Transcendence MumfordTate.Spec
variable {n : Type} [Fintype n] {q : ℕ}

abbrev Proj (n : Type) [Fintype n] (q : ℕ) := (n → ℂ) →L[ℂ] (Fin q → ℂ)
abbrev Lift (n : Type) [Fintype n] (q : ℕ) := (Fin q → ℂ) →L[ℂ] (n → ℂ)

/-- The sum map (x,z) ↦ L x + z has an inverse uniformly bounded on
its image for z in the moving kernel. Its norm is bounded by 1 + ‖L‖. -/
theorem uniform_sum {π : Proj n q} {P : ℕ → Proj n q} (hp : Tendsto P atTop (𝓝 π))
    {L : Lift n q} (hL : Function.RightInverse L π) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x z, P k z = 0 → ‖x‖ + ‖z‖ ≤ C * ‖L x + z‖ := by
  have h : Tendsto (fun k => ‖π - P k‖ * ‖L‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := π)).sub hp).norm.mul_const ‖L‖
  refine ⟨1 + (1 + ‖L‖) * (2 * (‖π‖ + 1)),?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hp.norm.eventually (gt_mem_nhds (by linarith : ‖π‖ < ‖π‖ + 1))] with k hk hk'
  intro x z hz
  have hl : ‖(π - P k) (L x)‖ ≤ 1/2 * ‖x‖ := calc
    _ ≤ ‖π - P k‖ * ‖L x‖ := (π - P k).le_opNorm _
    _ ≤ ‖π - P k‖ * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
  rw [sub_apply,hL x] at hl
  have hp' : ‖P k (L x)‖ ≤ (‖π‖+1) * ‖L x + z‖ := calc
    _ = ‖P k (L x + z)‖ := by rw [map_add,hz,add_zero]
    _ ≤ ‖P k‖ * ‖L x + z‖ := (P k).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right hk'.le (norm_nonneg _)
  have hx : ‖x‖ ≤ 2 * (‖π‖ + 1) * ‖L x + z‖ := by
    have := norm_sub_norm_le x (P k (L x))
    linarith
  have hz' : ‖z‖ ≤ ‖L x + z‖ + ‖L‖ * ‖x‖ := by
    have hh := norm_sub_le (L x + z) (L x)
    rw [add_sub_cancel_left] at hh
    exact hh.trans (add_le_add le_rfl (L.le_opNorm _))
  linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg L)]

theorem moving_injective {π : Proj n q} {L : Lift n q}
    {C : ℝ} (h : ∀ x z, π z = 0 → ‖x‖ + ‖z‖ ≤ C * ‖L x + z‖) :
    Function.Injective (π.toLinearMap.comp L.toLinearMap) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change π (L x) = 0 at hx
  have hh := h x (-(L x)) (by rw [map_neg,hx,neg_zero])
  rw [add_neg_cancel,norm_zero,mul_zero] at hh
  exact norm_le_zero_iff.mp (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hh)

/-- The smaller ordinary flag is fixed on the source, including the whole
space at the lowest step. -/
def trimmed (N : ℕ) (G : Filtration n) (π : Proj n q) (L : Lift n q) : Filtration n :=
  fun j => if j ≤ -(N:ℤ) then ⊤ else ((G j).map π.toLinearMap).map L.toLinearMap

variable [DecidableEq n] {G : Filtration n} {B : Pairing n}

theorem trimmed_le (hg : B.Pure G) (π : Proj n q) (L : Lift n q)
    (h : ∀ j, ((G j).map π.toLinearMap).map L.toLinearMap ≤ G j) :
    trimmed B.L G π L ≤ G := by
  intro j
  unfold trimmed
  split
  · exact hg.top ▸ hg.anti (by assumption)
  · exact h j

omit [DecidableEq n] in
theorem trimmed_index (G : Filtration n) (π P : Proj n q) (L : Lift n q) (N : ℕ)
    (h : Function.Injective (P.toLinearMap.comp L.toLinearMap)) :
    indexSum N (fun j => ((trimmed N G π L) j).map P.toLinearMap) =
      indexSum N (fun j => (G j).map π.toLinearMap) := by
  have hd (j : ℤ) (hj : -(N:ℤ) < j) :
      finrank ℂ (((trimmed N G π L) j).map P.toLinearMap) =
      finrank ℂ ((G j).map π.toLinearMap) := by
    rw [trimmed,ite_eq_right (not_le.mpr hj),← Submodule.map_comp]
    exact ((G j).map π.toLinearMap |>.equivMapOfInjective _ h).finrank_eq.symm
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [hd _ (by omega),hd _ (by omega)]

end AbsoluteHodge.Isolate
