module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.IndexBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.HeightBounds
import OAI.NumberTheory.Transcendence.Groups.VecSpan

/-! The rational height and saturation index in the orbit estimate suffice
for the column certificate on the single orbit. Index zero is excluded
explicitly since mathlib uses it for infinite index. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ArithmeticOrbits
variable {I : Type} [Fintype I] {k : ℕ → ℝ} {X : ℕ → Set (I → ℚ_[2])}

structure SpanIndex (k : ℕ → ℝ) (X : ℕ → Set (I → ℚ_[2])) : Prop where
  rational : ∃ S : ℕ → Submodule ℚ (I → ℚ), SubpowerHeightSpace atTop k S ∧
    ∀ᶠ n in atTop, dyad (S n) = Submodule.span ℚ_[2] (X n)
  finite : ∀ᶠ n in atTop, 0 < saturationIndex (X n)
  index : Quiet atTop k (fun n => (saturationIndex (X n) : ℝ))

theorem SpanIndex.comb (h : SpanIndex k X) (hk : Tendsto k atTop atTop) :
    Comb atTop k X := by
  let : Grows atTop k := ⟨hk⟩
  obtain ⟨S,hS,eq⟩ := h.rational
  obtain ⟨A,ha,hs⟩ := (subpowerHeightSpace_iff S).mp hS
  let d := fun n => saturationIndex (X n)
  have hd : Quiet atTop k (fun n => (d n : ℤ)) :=
    h.index.mono (.of_forall fun n => by simp [d])
  refine ⟨fun n => (d n : ℤ) • A n,fun i j => hd.mul (ha i j),?_⟩
  filter_upwards [hs,eq,h.finite] with n hn he hn'
  let v : I → I → ℚ_[2] := fun i j => A n j i
  have span : Submodule.span ℚ_[2] (Set.range v) = Submodule.span ℚ_[2] (X n) := by
    rw [← he,← hn]
    change _ = Groups.vecSpan (algebraMap ℚ ℚ_[2]) _
    rw [Groups.vecSpan_span_range]
    congr 2
  have base (i) : v i ∈ overSpan (X n) := by
    constructor
    · change v i ∈ Submodule.span ℚ_[2] (X n)
      rw [← span]
      exact Submodule.subset_span (Set.mem_range_self _)
    · intro j
      change ‖(A n j i : ℚ_[2])‖ ≤ 1
      rw [← PadicInt.coe_intCast]
      exact (A n j i : ℤ_[2]).property
  have step : (fun i j => (((d n : ℤ) • A n) j i : ℚ_[2])) =
      fun i => (d n : ℚ_[2]) • v i := by
    funext i j
    simp [v,Matrix.smul_apply]
  dsimp only
  rw [step]
  constructor
  · intro i
    rw [congrFun step i, Nat.cast_smul_eq_nsmul]
    exact (innerSpan (X n)).nsmul_relIndex_mem (base i)
  · rw [← span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have nz : (d n : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
      exact (Submodule.smul_mem_iff _ nz).mp (Submodule.subset_span ⟨i,rfl⟩)

theorem spanIndex_iff (hk : Tendsto k atTop atTop)
    (hx : ∀ᶠ n in atTop, ∀ v ∈ X n, IntegralAtTwo v) :
    SpanIndex k X ↔ Comb atTop k X := by
  refine ⟨fun h => h.comb hk,fun h => ?_⟩
  have b := h.bounty hk hx
  exact ⟨b.rational,b.finite,b.index⟩

#print axioms spanIndex_iff
end AbsoluteHodge.Bridge.RankTest
