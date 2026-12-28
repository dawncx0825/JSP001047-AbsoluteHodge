module
public import Polar.ActionLift

/-! A total action preserves each line in a degree of dimension at most one. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology

theorem thin_complex {V : Type} [AddCommGroup V] [Module ℚ V]
    (ht : ∀ x y : V, x ≠ 0 → ∃ c : ℚ, y = c • x)
    (u v : ℂ ⊗[ℚ] V) (hu : u ≠ 0) : ∃ c : ℂ, v = c • u := by
  have h : ∃ x : V, x ≠ 0 := by
    by_contra! e
    apply hu
    clear hu
    induction u using induction_emb with
    | emb x => rw [e x, map_zero]
    | add => simp [*]
    | smul => simp [*]
  obtain ⟨x,hx⟩ := h
  have H (w : ℂ ⊗[ℚ] V) : ∃ c : ℂ, w = c • emb ℂ x := by
    induction w using induction_emb with
    | emb z =>
      obtain ⟨c,rfl⟩ := ht x z hx
      exact ⟨c, by rw [map_smul, Rat.cast_smul_eq_qsmul]⟩
    | add a b ha hb =>
      obtain ⟨c,rfl⟩ := ha
      obtain ⟨d,rfl⟩ := hb
      exact ⟨c+d, (add_smul ..).symm⟩
    | smul a b hb =>
      obtain ⟨c,rfl⟩ := hb
      exact ⟨a*c, (mul_smul ..).symm⟩
  obtain ⟨c,rfl⟩ := H u
  obtain ⟨d,rfl⟩ := H v
  have hn : c ≠ 0 := by intro e; apply hu; rw [e,zero_smul]
  exact ⟨d/c,by rw [smul_smul, div_mul_cancel₀ _ hn]⟩

theorem line_action {R : Type} [CommRing R] (Y : QP R) (b : R →+* Qbar)
    (ht : ∀ x y : (Y.B (arch b) ℚ).slice 2, x ≠ 0 → ∃ c : ℚ, y = c • x)
    (a : (Y.B (arch b) ℂ).slice 2) :
    ∀ᶠ σ in 𝓝 1, ∃ c : ℂ, c ≠ 0 ∧ totalAct Y b 0 σ a.val = c • a.val := by
  obtain ⟨u,rfl⟩ := (Y.inflateN_bijective ℂ (arch b) 2).surjective a
  let W := (Y.realizeN b 2).twist (↑(0 : ℕ))
  obtain ⟨H,ho,_,ha⟩ := W.exists_acts
  filter_upwards [ho.mem_nhds H.one_mem] with σ hσ
  rw [totalAct_slice]
  by_cases hu : u = 0
  · exact ⟨1,one_ne_zero,by simp [hu]⟩
  obtain ⟨c,hc⟩ := thin_complex ht u (W.rhoC σ u) hu
  refine ⟨c,?_,?_⟩
  · intro e
    have h := congrArg (W.rhoC σ⁻¹) hc
    rw [← Module.End.mul_apply, ← ha.rhoC_mul (H.inv_mem hσ) hσ, inv_mul_cancel,
      rhoC_one, Module.End.one_apply, e, zero_smul, map_zero] at h
    exact hu h
  · rw [hc,map_smul]; rfl

end AbsoluteHodge.Polar
