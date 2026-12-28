module
public import Bridge.SeedHaze
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate

/-! Preserve the distinguished coordinate while selecting a single stage. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedHaze
open Filter Real MvPolynomial OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds Heights Schanuel.PolynomialGap Arith.Elim
variable {ι : Type} {x : ι → ℂ} {m : ℕ} {idx : Fin m → ι} {r : ℝ}

theorem permute (h : MaximalGap x idx r) (e : Equiv.Perm (Fin m)) :
    MaximalGap x (idx ∘ e) r := by
  refine ⟨h.toRecurrentGap.reindex e.injective,?_⟩
  intro i t hc
  apply h.stop i t
  have h' := hc.reindex (Equiv.optionCongr e.symm).injective
  have eq : snoc (x ∘ idx ∘ e) (x i) ∘ (Equiv.optionCongr e.symm) =
      snoc (x ∘ idx) (x i) := by
    ext1 j
    cases j with
    | none => rfl
    | some j =>
      change x (idx (e (e.symm j))) = x (idx j)
      rw [e.apply_symm_apply]
  rwa [eq] at h'

theorem first [Fintype ι] (i : ι) (hi : Transcendental ℚ (x i)) :
    ∃ (d : ℕ) (a : Fin (d+1) → ι) (t : ℝ), a 0 = i ∧ MaximalGap x a t := by
  obtain ⟨d,a,t,⟨j,rfl⟩,h⟩ := exists_maximalGap x i hi
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    exact ⟨d,a ∘ Equiv.swap 0 j,t,by simp,permute h (Equiv.swap 0 j)⟩

theorem haze (h : MaximalGap x idx r) (s : Stage) {u : ℕ → ℕ}
    (hu : Tendsto u atTop atTop)
    (hb : ∀ n, 2 ≤ u n ∧ (u n : ℝ) ≤ s.k n ∧ s.k n ≤ (u n : ℝ)^3)
    (i : ι) : ∃ P, Haze s (fun j => Option.elim j (x i) (x ∘ idx)) P := by
  apply of_small
  intro t ht
  let v := min t (1/20)
  have hv : 0 < v := lt_min ht (by norm_num)
  have hv' : v < 1/10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [hu.eventually (h.approx i v hv hv')] with n hn
  obtain ⟨P,hp,hf,he⟩ := hn
  have hle : amp (u n) v ≤ s.k n ^ t :=
    (amp_mono (le_trans (by decide) (hb n).1) (min_le_left t _)).trans
      (rpow_le_rpow (Nat.cast_nonneg _) (hb n).2.1 ht.le)
  refine ⟨P,hp,hf.deg.trans hle,((coeffBound_iff_log hp).mp hf.coeff).trans hle,?_⟩
  apply he.le.trans
  apply exp_le_exp.mpr
  apply neg_le_neg
  simpa only [amp, rpow_ofNat] using (hb n).2.2

end AbsoluteHodge.Bridge.SeedHaze
