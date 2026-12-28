module
public import Bridge.CurveStage
public import Bridge.LiftTower

/-! Rational parameters for a curve over a field of positive transcendence
degree. The map to the polynomial ring and the map to the marked field
are both injective. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Cardinal Polynomial
open scoped nonZeroDivisors

abbrev Parameters (n : ℕ) := MvPolynomial (Fin n) ℚ

theorem parameters (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B]
    {n : ℕ} (hd : Algebra.trdeg ℚ B = n) :
    ∃ u : Parameters n →+* B, Function.Injective u := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ B
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_fin n).trans (hs.cardinalMk_eq_trdeg.trans hd).symm)
  exact ⟨(MvPolynomial.aeval (R := ℚ) (Subtype.val ∘ e)).toRingHom,
    algebraicIndependent_iff_injective_aeval.mp (hs.1.comp _ e.injective)⟩

theorem curve_parameters (k K : Type) [Field k] [Field K] [Algebra ℚ k]
    [Algebra k K] [Algebra ℚ K] [IsScalarTower ℚ k K]
    (hd : Algebra.trdeg ℚ k < ℵ₀) (hr : Algebra.trdeg k K = 1) :
    ∃ (n : ℕ) (u : Parameters n →+* k[X]) (w : k[X] →+* K),
      Function.Injective u ∧ Function.Injective w ∧
      w.comp (algebraMap k k[X]) = algebraMap k K ∧ Algebra.trdeg ℚ K = n := by
  obtain ⟨m,hm⟩ := lt_aleph0.mp hd
  obtain ⟨u,hu⟩ := parameters k[X] (n := m+1) (by
    rw [← trdeg_add_eq ℚ k,hm,Polynomial.trdeg_of_isDomain,Nat.cast_succ])
  obtain ⟨_,_,_,_,_⟩ := line_field k K hr
  let F := FractionRing k[X]
  refine ⟨m+1,u,algebraMap k[X] K,hu,?_,(IsScalarTower.algebraMap_eq k k[X] K).symm,?_⟩
  · rw [IsScalarTower.algebraMap_eq k[X] F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective k[X] F)
  · rw [← trdeg_add_eq ℚ k,hm,hr,Nat.cast_succ]

theorem rational_parameters {K : Type} [Field K] [Algebra ℚ K]
    {n : ℕ} (hd : Algebra.trdeg ℚ K = n) (v : Parameters n →+* K)
    (hv : Function.Injective v) :
    letI := v.toAlgebra
    ∃ (_ : Algebra (FractionRing (Parameters n)) K)
      (_ : IsScalarTower (Parameters n) (FractionRing (Parameters n)) K),
      Algebra.IsAlgebraic (FractionRing (Parameters n)) K := by
  let B := Parameters n
  let F := FractionRing B
  let _ := v.toAlgebra
  have hi : Function.Injective (algebraMap B K) := hv
  let _ : Algebra F K := (IsFractionRing.lift hi (K := F)).toAlgebra
  have hh : IsScalarTower B F K :=
    .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hi x).symm
  have tower := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := F) (A := K) fun x =>
    DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ K)
      ((algebraMap F K).comp (algebraMap ℚ F))) x
  have ha : Algebra.IsAlgebraic B F := IsLocalization.isAlgebraic F (nonZeroDivisors B)
  have hF : Algebra.trdeg ℚ F = n := by
    rw [← trdeg_add_eq ℚ B,trdeg_eq_zero (R := B),add_zero]
    simp [B,Parameters,MvPolynomial.trdeg_of_isDomain]
  have he := trdeg_add_eq ℚ F (A := K)
  rw [hF,hd,add_comm] at he
  refine ⟨_,hh,trdeg_eq_zero_iff.mp ?_⟩
  exact le_zero_iff.mp ((add_le_add_iff_of_lt_aleph0 natCast_lt_aleph0).mp (by rw [he,zero_add]))

end AbsoluteHodge.Bridge
