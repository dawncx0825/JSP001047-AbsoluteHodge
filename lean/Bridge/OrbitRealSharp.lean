module
public import Bridge.OrbitRealPencil
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoReader

/-! Reuse the geometric sharp-variation criterion on a subrepresentation.
Only an injection into the relative cohomology representation is needed.
The loops may be an arbitrary family with no group structure. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : HodgeSystem p C.W ι}

private theorem one_line (T : GL ι ℚ) (f : (ι → ℚ) →ₗ[ℚ] ℚ)
    (h : ∀ x, f x = 0 → T.val *ᵥ x = x) :
    ∃ δ : ι → ℚ, ∀ x, T.val *ᵥ x - x ∈ ℚ ∙ δ := by
  by_cases all : ∀ x, f x = 0
  · exact ⟨0, fun x => by rw [h x (all x),sub_self]; exact zero_mem _⟩
  obtain ⟨y,hy⟩ := not_forall.mp all
  refine ⟨T.val *ᵥ y - y,fun x => Submodule.mem_span_singleton.mpr ⟨f x / f y,?_⟩⟩
  have eq := h (x - (f x / f y) • y) (by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,sub_self])
  rw [mulVec_sub,mulVec_smul] at eq
  rw [smul_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp eq).symm

variable {G E : Type} [AddCommGroup E] [Module ℚ E]
    {ρ : G → (E ≃ₗ[ℚ] E)} (sharp : SharpVariation ρ)
    (i : (ι → ℚ) →ₗ[ℚ] E) (hi : Function.Injective i)
    (realize : ∀ g, ∃ a, C.Orbit V.toArithmeticSystem C.W.zero a ∧
      ∀ v, i (a.val *ᵥ v) = ρ g (i v))

include sharp hi realize in
theorem pencil_of_sharp : Nonempty (Pencil C V.toArithmeticSystem G) := by
  choose t loop act using realize
  obtain ⟨m,⟨f,hf⟩,fix⟩ := sharp
  let T (g : G) := (t g)⁻¹ * (t m * t g)
  have cancel (g : G) (x : ι → ℚ) :
      (t g).val *ᵥ ((T g).val *ᵥ x) = (t m).val *ᵥ ((t g).val *ᵥ x) := by
    unfold T
    rw [mulVec_mulVec,← Units.val_mul,mul_inv_cancel_left,Units.val_mul,← mulVec_mulVec]
  refine ⟨⟨T,fun g => (loop g).inv.mul ((loop m).mul (loop g)),?_,?_,?_⟩⟩
  · intro g
    apply one_line _ ((f.comp i).comp (t g).val.mulVecLin)
    intro x hx
    apply mulVec_injective_iff_isUnit.mpr (t g).isUnit
    apply hi
    rw [cancel,act m]
    exact hf _ hx
  · intro a b
    refine ⟨(t b)⁻¹ * t a,(loop b).inv.mul (loop a),?_⟩
    simp [T,mul_assoc]
  · intro x hx
    apply hi
    rw [map_zero]
    apply fix
    intro g
    rw [← act g,← act m,← cancel,hx]

include sharp hi realize in
theorem irred_of_sharp (h : V.IntegralVariation 0) :
    IrredAtHome C V.toArithmeticSystem :=
  (pencil_of_sharp sharp i hi realize).some.irred h

end AbsoluteHodge.Bridge.Disk
