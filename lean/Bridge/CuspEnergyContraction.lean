module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalStar
import all OAI.NumberTheory.Transcendence.Geo.Kahler.TangentStar

/-! The two contraction terms are an exact sum of squares. This gives
a bound for wedging a real differential, with no dependence on the
condition number of a coordinate metric. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Module Ext
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 2100000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] {m : ℕ} {ω : Ext E} {b : Basis (Fin m) ℝ E}
    (h : Positive ω) (hb : Paired b)

include h hb

theorem density_nonneg (x : Ext E) : 0 ≤ density ω b x x := by
  by_cases e : x = 0
  · rw [e,map_zero]
  · exact (h.density_pos (h.eval_pow_pos b hb)
      (by rw [finrank_eq_card_basis b,Fintype.card_fin]) e).le

theorem density_hermitian (x y : Ext E) :
    conj (density ω b x y) = density ω b y x := by
  have aim (a c : Ext E) : (density ω b a c).im + (density ω b c a).im = 0 := by
    have self (z : Ext E) : (density ω b z z).im = 0 := (density_nonneg h hb z).2.symm
    simpa only [map_add, LinearMap.add_apply, Complex.add_im, self, zero_add, add_zero] using self (c+a)
  apply Complex.ext
  · simpa [LinearMap.map_smulₛₗ, add_neg_eq_zero] using aim x (Complex.I • y)
  · exact neg_eq_of_add_eq_zero_right (aim x y)

theorem density_cartan (v : E) (x : Ext E) :
    density ω b (ι (flat ω v) * x) (ι (flat ω v) * x) +
      density ω b (contract v x) (contract v x) =
        flat ω v v * density ω b x x := by
  rw [density_ι_mul h,contract_ι_mul,map_sub,map_smul,smul_eq_mul,
    ← density_hermitian h hb (ι (flat ω v) * contract v x),density_ι_mul h,
    density_hermitian h hb,sub_add_cancel]

theorem density_contraction (v : E) (x : Ext E) :
    density ω b (contract v x) (contract v x) ≤ flat ω v v * density ω b x x := by
  rw [← density_cartan h hb]
  exact le_add_of_nonneg_left (density_nonneg h hb _)

theorem density_wedge (v : E) (x : Ext E) :
    density ω b (ι (flat ω v) * x) (ι (flat ω v) * x) ≤
      flat ω v v * density ω b x x := by
  rw [← density_cartan h hb]
  exact le_add_of_nonneg_right (density_nonneg h hb _)

theorem density_scalar (v : E) :
    density ω b (ι (flat ω v)) (ι (flat ω v)) = flat ω v v * density ω b 1 1 := by
  simpa using density_cartan h hb v 1

theorem density_wedge_le {c : ℂ} {x : Ext E}
    (hx : density ω b x x ≤ c * density ω b 1 1) (l : E →L[ℝ] ℝ) :
    let z := ι (Complex.ofRealCLM.comp l)
    density ω b (z * x) (z * x) ≤ c * density ω b z z := by
  obtain ⟨v,e⟩ := h.exists_flat l
  dsimp only
  rw [← e,density_scalar h hb,mul_left_comm]
  refine (density_wedge h hb v x).trans (mul_le_mul_of_nonneg_left hx ?_)
  by_cases h₀ : v = 0
  · simp [h₀]
  · exact (h.flat_pos v h₀).le

#print axioms density_cartan
#print axioms density_wedge_le
end AbsoluteHodge.Bridge.Disk.Shore
