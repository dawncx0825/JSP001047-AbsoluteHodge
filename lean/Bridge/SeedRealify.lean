module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Height
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Separating real and imaginary parts for sign tests.
All new coefficients lie in the one fixed field ℚ(i). -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open OAI.NumberTheory.Transcendence Arith PeriodBounds.ReturnBounds MvPolynomial
open scoped MvPolynomialNorm
open Real

def joinParts {ι : Type} (u : Sum ι ι → ℝ) (i : ι) : ℂ :=
  (u (.inl i) : ℂ) + (u (.inr i) : ℂ) * Complex.I

private abbrev GI := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)

private theorem degree_i : FiniteDimensional ℚ GI ∧ Module.finrank ℚ GI ≤ 2 := by
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (-1)
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hz : Polynomial.aeval Complex.I f = 0 := by simp [f,Complex.I_sq]
  have hi : IsIntegral ℚ Complex.I := ⟨f,hm,hz⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional hi,?_⟩
  rw [GI,IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ hz) hm.ne_zero).trans
    Polynomial.natDegree_X_pow_sub_C.le

private theorem gauss_bound {z : ℂ} (hz : z ∈ Set.range GaussianInt.toComplex)
    {q : ℝ} (hq : 4 ≤ q) (hn : ‖z‖ ≤ exp (q^2)) :
    z ∈ GI ∧ height z ≤ q^3 := by
  obtain ⟨w,rfl⟩ := hz
  change ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ ≤ _ at hn
  let i : GI := ⟨Complex.I,IntermediateField.mem_adjoin_simple_self ℚ Complex.I⟩
  let x : GI := w.re + (w.im : GI) * i
  have eq : GI.val x = GaussianInt.toComplex w := by
    change GI.val x = (w.re : ℂ) + (w.im : ℂ) * Complex.I
    simp [x,i]
  refine ⟨eq ▸ x.2,?_⟩
  let _ := degree_i.1
  have hi : height i = 0 := height_eq_zero_of_pow_eq_one (n := 4) (by decide)
    (by apply Subtype.ext;exact Complex.I_pow_four)
  have hb (a : ℤ) (ha : |(a : ℝ)| ≤ exp (q^2)) : height (a : GI) ≤ q^2 := by
    rw [height_intCast,Int.norm_eq_abs]
    exact (log_le_iff_le_exp (by positivity)).mpr (max_le (one_le_exp (sq_nonneg _)) ha)
  have hr : height (w.re : GI) ≤ q^2 := hb _ (by
    simpa using (Complex.abs_re_le_norm _).trans hn)
  have hm : height (w.im : GI) ≤ q^2 := hb _ (by
    simpa using (Complex.abs_im_le_norm _).trans hn)
  rw [← eq,height_map]
  refine (height_add_le _ _).trans ((add_le_add le_rfl (add_le_add hr
    ((height_mul_le _ _).trans (add_le_add hm hi.le)))).trans ?_)
  have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg q)]

variable {ι : Type}

private def cell (i : ι) : MvPolynomial (Sum ι ι) ℂ :=
  X (.inl i) + X (.inr i) * C Complex.I

private def splitPoly (P : MvPolynomial ι ℤ) :=
  bind₁ cell (MvPolynomial.map (algebraMap ℤ ℂ) P)

private theorem gauss_coeff (P : MvPolynomial ι ℤ) (d : Sum ι ι →₀ ℕ) :
    (splitPoly P).coeff d ∈ Set.range GaussianInt.toComplex := by
  let a : GaussianInt := ⟨0,1⟩
  let v (i : ι) : MvPolynomial (Sum ι ι) GaussianInt := X (.inl i) + X (.inr i) * C a
  let R := bind₁ v (MvPolynomial.map (algebraMap ℤ GaussianInt) P)
  have ha : GaussianInt.toComplex a = Complex.I := by
    change ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I = _
    simp
  have he : MvPolynomial.map GaussianInt.toComplex R = splitPoly P := by
    unfold R
    rw [map_bind₁,map_map,
      RingHom.ext_int (GaussianInt.toComplex.comp (algebraMap ℤ GaussianInt)) (algebraMap ℤ ℂ)]
    simp [v,ha,splitPoly]
    rfl
  exact ⟨R.coeff d,by rw [← he]; exact (coeff_map _ _ _).symm⟩

private theorem split_degree (P : MvPolynomial ι ℤ) :
    (splitPoly P).totalDegree ≤ P.totalDegree := by
  have hd (i : ι) : (cell i).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
    simp
  refine (totalDegree_bind₁_le hd _).trans ?_
  rw [mul_one,totalDegree_map_of_injective (show Function.Injective (algebraMap ℤ ℂ)
    from Int.cast_injective)]

private theorem split_norm [Fintype ι] {q : ℝ} (hq : (Nat.card ι : ℝ) + 4 ≤ q)
    {P : MvPolynomial ι ℤ} (hp : SizeBound q P) :
    ‖splitPoly P‖ ≤ exp (q^2) := by
  have hn (i : ι) : ‖cell i‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_mul_le _ _)).trans ?_)
    simp [norm_X,norm_C]
    norm_num
  have hc (a : ℤ) : ‖algebraMap ℤ ℂ a‖ = ‖a‖ := by
    simp [Complex.norm_intCast,Int.norm_eq_abs]
  refine (norm_bind₁_le_pow one_le_two hn _).trans ?_
  rw [norm_map hc,totalDegree_map_of_injective (show Function.Injective (algebraMap ℤ ℂ)
    from Int.cast_injective)]
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine (mul_le_mul hp.2.norm_le (pow_le_pow_left₀ (by norm_num) h2 P.totalDegree)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg (α := ℝ) (Nat.card ι)),
    mul_le_mul_of_nonneg_right hq ((Nat.cast_nonneg _).trans hp.1)]

theorem realify {ι : Type} [Fintype ι] :
    ∃ N : ℕ, ∀ q : ℝ, (Nat.card ι : ℝ) + 4 ≤ q →
      ∀ P : MvPolynomial ι ℤ, SizeBound q P →
        ∃ Q : MvPolynomial (Sum ι ι) ℂ, LowPoly (q^N) Q ∧
          ∀ u : Sum ι ι → ℝ, eval (fun i => (u i : ℂ)) Q = aeval (joinParts u) P := by
  refine ⟨3,fun q hq P hp => ?_⟩
  have h4 : 4 ≤ q := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hq
  have h3 : q ≤ q^3 := le_self_pow₀ (by linarith) (by decide)
  have hc (d) := gauss_bound (gauss_coeff P d) h4
    ((norm_coeff_le _ _).trans (split_norm hq hp))
  refine ⟨splitPoly P,⟨(Nat.cast_le.mpr (split_degree P)).trans (hp.1.trans h3),
    GI,degree_i.1,?_,fun d => (hc d).1,fun d => (hc d).2⟩,?_⟩
  · have : (Module.finrank ℚ GI : ℝ) ≤ 2 := by exact_mod_cast degree_i.2
    linarith
  · intro u
    change aeval (R := ℂ) (fun i => (u i : ℂ)) (splitPoly P) = _
    rw [splitPoly,aeval_bind₁,aeval_eq_eval,eval_map]
    simp [cell,aeval_def]
    rfl

end AbsoluteHodge.Bridge.SeedRetention
