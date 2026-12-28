module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Simultaneous preservation of the full algebraic relation ideal of a tuple. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedIdeal
open Filter MvPolynomial OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds

/-- The same index works for every polynomial relation, by finite generation
of the kernel of evaluation. -/
theorem all_relations {ι : Type} [Fintype ι] {x : ι → ℂ} {S : ℕ → Set (ι → ℂ)}
    (h : ∀ P : MvPolynomial ι (algebraicClosure ℚ ℂ), aeval x P = 0 →
      ∀ᶠ n in atTop, ∀ y ∈ S n, aeval y P = 0) :
    ∀ᶠ n in atTop, ∀ y ∈ S n, ∀ P : MvPolynomial ι (algebraicClosure ℚ ℂ),
      aeval x P = 0 → aeval y P = 0 := by
  let I (z : ι → ℂ) := RingHom.ker (aeval (R := algebraicClosure ℚ ℂ) z)
  obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing (I x)
  change Ideal.span (t : Set _) = I x at ht
  have he : ∀ᶠ n in atTop, ∀ P ∈ (t : Set (MvPolynomial ι (algebraicClosure ℚ ℂ))), ∀ y ∈ S n, aeval y P = 0 := by
    apply (eventually_all_finite t.finite_toSet).mpr
    intro P hP
    apply h P
    have hm : P ∈ I x := ht ▸ Ideal.subset_span hP
    exact RingHom.mem_ker.mp hm
  filter_upwards [he] with n hn
  intro y hy P hp
  have hle : I x ≤ I y := by
    rw [← ht, Ideal.span_le]
    exact fun Q hQ => RingHom.mem_ker.mpr (hn Q hQ y hy)
  exact RingHom.mem_ker.mp (hle (RingHom.mem_ker.mpr hp))

/-- All coefficients lie in one finite extension and have bounded heights,
including the zero coefficients outside the support. -/
theorem eventually_low {ι : Type} [Fintype ι]
    (P : MvPolynomial ι (algebraicClosure ℚ ℂ)) :
    ∀ᶠ q : ℝ in atTop, LowPoly q (MvPolynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) P) := by
  let Q := MvPolynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) P
  let c := fun d => Q.coeff d
  have hf : (Set.range c).Finite := by
    refine ((Q.support.finite_toSet.image c).insert 0).subset ?_
    rintro _ ⟨d,rfl⟩
    by_cases hd : c d = 0
    · exact Or.inl hd
    · exact Or.inr ⟨d,mem_support_iff.mpr hd,rfl⟩
  let E := IntermediateField.adjoin ℚ (Set.range c)
  let : Finite (Set.range c) := hf
  have hE : FiniteDimensional ℚ E := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨d,rfl⟩
    apply IsAlgebraic.isIntegral
    apply mem_algebraicClosure_iff.mp
    dsimp [c,Q]
    rw [coeff_map]
    exact (P.coeff d).2
  obtain ⟨b,hb⟩ := (hf.image Arith.height).bddAbove
  filter_upwards [eventually_ge_atTop (Q.totalDegree : ℝ),
    eventually_ge_atTop (Module.finrank ℚ E : ℝ), eventually_ge_atTop b] with q hq he hh
  exact ⟨hq,E,hE,he,fun d => IntermediateField.subset_adjoin ℚ _ ⟨d,rfl⟩,
    fun d => (hb ⟨c d,⟨d,rfl⟩,rfl⟩).trans hh⟩

end AbsoluteHodge.Bridge.SeedIdeal
