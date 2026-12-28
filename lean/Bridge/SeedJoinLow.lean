module
public import Bridge.SeedRealify
import all Bridge.SeedRealify
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! Reassembling complex tuples from real coordinates multiplies the
common degree and height bounds by at most three. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open OAI.NumberTheory.Transcendence Arith PeriodBounds.ReturnBounds

theorem continuous_joinParts {ι : Type} : Continuous (@joinParts ι) := by
  apply continuous_pi
  intro i
  unfold joinParts
  fun_prop

theorem join_low : ∃ C : ℝ, ∀ {ι : Type} {q : ℝ} {u : Sum ι ι → ℝ},
    1 ≤ q → Low q (fun i => (u i : ℂ)) → Low (C * q) (joinParts u) := by
  refine ⟨3,?_⟩
  intro ι q u hq h
  obtain ⟨E,hE,hd,hm,hh⟩ := h
  let _ := degree_i.1
  let F := E ⊔ GI
  let v (j : Sum ι ι) : F := ⟨u j,(show E ≤ F from le_sup_left) (hm j)⟩
  let i : F := ⟨Complex.I, (show GI ≤ F from le_sup_right)
    (IntermediateField.mem_adjoin_simple_self ℚ Complex.I)⟩
  let z (j : ι) := v (.inl j) + v (.inr j) * i
  have hz (j : ι) : F.val (z j) = joinParts u j := rfl
  refine ⟨F,inferInstance,?_,fun j => hz j ▸ (z j).2,?_⟩
  · have hd' : (Module.finrank ℚ GI : ℝ) ≤ 2 := by exact_mod_cast degree_i.2
    have hmul := Nat.cast_le (α := ℝ) |>.mpr (IntermediateField.finrank_sup_le E GI)
    rw [Nat.cast_mul] at hmul
    exact hmul.trans ((mul_le_mul hd hd' (Nat.cast_nonneg _) (by linarith)).trans (by linarith))
  · have hv (j) : height (v j) ≤ q := by
      rw [← height_map F.val (v j)]
      exact hh j
    have hi : height i = 0 := height_eq_zero_of_pow_eq_one (n := 4) (by decide)
      (by apply Subtype.ext;exact Complex.I_pow_four)
    intro j
    rw [← hz,height_map]
    refine (height_add_le _ _).trans ((add_le_add le_rfl (add_le_add (hv (.inl j))
      ((height_mul_le _ _).trans (add_le_add (hv (.inr j)) hi.le)))).trans ?_)
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end AbsoluteHodge.Bridge.SeedRetention
