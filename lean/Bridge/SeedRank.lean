module
public import Bridge.SeedDual

/-! The marked row is normalized on every component. Any failure of
fixation therefore yields a subsequence with fixed orbit rank at least two. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix Module OAI.NumberTheory.Transcendence AbsoluteHodge.Isolate
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds OrbitMinor
attribute [local instance] binary
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {I : Type} [Fintype I] [DecidableEq I]
local notation "F" => ℚ_[2]

omit [DecidableEq I] in
theorem normalized_rank_one {D : Submodule F (Option I → F)}
    {x : Option I → F} (hx : x ∈ D) (hx1 : x none = 1)
    (hd : finrank F D ≤ 1) {y : Option I → F} (hy : y ∈ D) (hy1 : y none = 1) :
    y = x := by
  have ne : x ≠ 0 := fun h => one_ne_zero (hx1.symm.trans (congrFun h none))
  have eq : F ∙ x = D := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (by rwa [finrank_span_singleton ne])
  rw [← eq,Submodule.mem_span_singleton] at hy
  obtain ⟨a,rfl⟩ := hy
  simp only [Pi.smul_apply,smul_eq_mul,hx1,mul_one] at hy1
  rw [hy1,one_smul]

theorem fixed_rank_one {Z : Hall} (f : Pass Z W)
    {ρ : W.Anchor →* GL (Option I) ℤ_[2]} (v : I → ℤ)
    (hu : ∀ a, (rationalAction ρ a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (hd : finrank F (fieldSpan (orbit (pullbackRepHom f ρ) (mark v))) ≤ 1) :
    ∀ a ∈ arithmetic ρ f, coords F v ᵥ* a.val = coords F v := by
  let D := fieldSpan (orbit (pullbackRepHom f ρ) (mark v))
  have mem (a) (ha : a ∈ arithmetic ρ f) : coords F v ᵥ* a.val ∈ D := by
    obtain ⟨t,rfl⟩ := (mem_arithmetic _ _).mp ha
    refine Submodule.subset_span ⟨t,?_⟩
    change (algebraMap ℤ_[2] F) ∘ ((fun i => (mark v i : ℤ_[2])) ᵥ*
      (pullbackRepHom f ρ t).val) = _
    have hh : (algebraMap ℤ_[2] F) ∘ (fun i => (mark v i : ℤ_[2])) = coords F v := by
      rw [← coords_mark]
      ext i
      simp
    funext j
    rw [Function.comp_apply,RingHom.map_vecMul,hh]
    rfl
  have hin : coords F v ∈ D := by simpa using mem 1 (Subgroup.one_mem _)
  intro a ha
  refine normalized_rank_one hin rfl hd (mem a ha) ?_
  have he := arithmetic_unit hu f a ha
  rw [mulVec_single_one] at he
  change coords F v ⬝ᵥ a.val.col none = 1
  rw [he,dotProduct_single, mul_one]
  rfl

end AbsoluteHodge.Bridge
