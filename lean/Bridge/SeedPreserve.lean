module
public import Bridge.SeedCell
public import Bridge.SeedRealify
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds

/-! Preserve all equations and the principal open under real sign sampling. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter MvPolynomial SignType OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds
variable {ι σ : Type} {q : ℝ}

theorem size_rename {P : MvPolynomial σ ℤ} (hp : SizeBound q P)
    {f : σ → ι} (hf : Function.Injective f) : SizeBound q (rename f P) := by
  classical
  have hd : ((rename f P).totalDegree : ℝ) ≤ P.totalDegree :=
    Nat.cast_le.mpr (totalDegree_rename_le ..)
  refine ⟨hd.trans hp.1,fun d => ?_⟩
  by_cases he : d ∈ Set.range (Finsupp.mapDomain f)
  · obtain ⟨j,rfl⟩ := he
    rw [coeff_rename_mapDomain f hf]
    exact hp.2.weaken (sub_le_sub_left hd q) j
  rw [coeff_rename_eq_zero _ _ _ (fun j h => (he ⟨j,h⟩).elim),norm_zero]
  exact (Real.exp_pos _).le

def SameZeros (q : ℝ) (x y : ι → ℂ) : Prop :=
  ∀ P : MvPolynomial ι ℤ, SizeBound q P → (aeval y P = 0 ↔ aeval x P = 0)

theorem zero_transfer (ι : Type) [Fintype ι] :
    ∃ N : ℕ, ∀ q : ℝ, (Nat.card ι : ℝ) + 4 ≤ q →
      ∀ x y : Sum ι ι → ℝ, sameSigns (q ^ N) x y → SameZeros q (joinParts x) (joinParts y) := by
  obtain ⟨N,hN⟩ := realify (ι := ι)
  refine ⟨N,fun q hq x y hs P hp => ?_⟩
  obtain ⟨Q,hQ,h⟩ := hN q hq P hp
  obtain ⟨hr,hi⟩ := hs Q hQ
  rw [h,h] at hr hi
  rw [Complex.ext_iff,Complex.ext_iff,Complex.zero_re,Complex.zero_im]
  exact and_congr (by rw [← sign_eq_zero_iff,hr,sign_eq_zero_iff])
    (by rw [← sign_eq_zero_iff,hi,sign_eq_zero_iff])

theorem SameZeros.restrict {x y : ι → ℂ} (hs : SameZeros q x y)
    {f : σ → ι} (hf : Function.Injective f) : SameZeros q (x ∘ f) (y ∘ f) := by
  intro P hp
  have h := hs _ (size_rename hp hf)
  rwa [aeval_rename,aeval_rename] at h

theorem SameZeros.solves [Fintype ι] {idx : σ → ι} {e : Equations idx}
    {x y : σ ⊕ ι → ℂ} (hs : SameZeros q x y)
    (hc : e.Costs q) (hx : e.Solves (x ∘ Sum.inl) (x ∘ Sum.inr)) :
    e.Solves ((y ∘ Sum.inr) ∘ idx) (y ∘ Sum.inr) := by
  have hy : e.Solves (y ∘ Sum.inl) (y ∘ Sum.inr) := by
    constructor
    · have h := hs.restrict Sum.inl_injective _ hc.bound_D
      exact isUnit_iff_ne_zero.mpr fun h0 => hx.good.ne_zero (h.mp h0)
    · intro i
      let f : Option σ → σ ⊕ ι := fun j => Option.elim j (Sum.inr i) Sum.inl
      have hf : Function.Injective f := by
        intro a b
        cases a <;> cases b <;> simp [f,Option.elim]
      have ht (w : σ ⊕ ι → ℂ) :
          w ∘ f = fun j => Option.elim j ((w ∘ Sum.inr) i) (w ∘ Sum.inl) := by
        funext j
        cases j <;> rfl
      have hz := hs.restrict hf _ (hc.bounded i)
      rw [ht,ht] at hz
      exact hz.mpr (hx.value i)
  rwa [hy.coord]

end AbsoluteHodge.Bridge.SeedRetention

