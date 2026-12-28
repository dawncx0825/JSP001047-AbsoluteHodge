module
public import Bridge.ReadingWeil
public import Bridge.CuspHarmonicEstimate
public import Bridge.CuspMetricUniform

/-! In even middle degree the Tate normalization exactly cancels the
sign between the analytic Weil operator and the coordinate operator. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Betti
open Matrix IteratedPeriods IteratedPeriods.Monodromy MumfordTate.Spec TopologicalSpace
open scoped ComplexOrder
set_option maxHeartbeats 2200000
variable {J : Type} [Fintype J] [DecidableEq J]
    {Q : Pairing J} {F : Filtration J} {a i : ℤ}
    {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [CompactSpace X] [MetrizableSpace X] [DrCmp] (τ : KForm X)

-- The scalar criterion from Geo.Kahler.GaugePolar, specialized to this chart.
private lemma posDef_dot {M : Matrix J J ℂ}
    (h : ∀ x : J → ℂ, x ≠ 0 → 0 < star x ⬝ᵥ (M *ᵥ x)) : M.PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun _ => h _⟩
  rw [← Matrix.isSymmetric_toEuclideanLin_iff,
    LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  rw [← inner_conj_symm (𝕜 := ℂ) (y := v), starRingEnd_self_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = _
  symm
  by_cases hv : v.ofLp = 0
  · simp [hv]
  exact Complex.conj_eq_iff_im.mpr (h _ hv).2.symm

namespace FiberMetric
variable {τ} {e : (J → ℂ) ≃ₗ[ℂ] cohom ℂ X i} {n : ℕ}
    (m : FiberMetric τ Q F a i e) (hd : PureDim X n)
    {B : cohom ℂ X i →ₗ[ℂ] cohom ℂ X i →ₗ[ℂ] ℂ}
    (hb : (cupOp ℂ X).LefForm n τ.betti i B)
    {D : Mat J} (coeff : ∀ j k, B (e (Pi.single j 1)) (e (Pi.single k 1)) = D j k)

include coeff in
theorem matrix_val (u v : J → ℂ) : B (e u) (e v) = u ⬝ᵥ D *ᵥ v := by
  have un (w : J → ℂ) : e w = ∑ j, w j • e (Pi.single j 1) := by
    simp only [← map_smul e, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [un u,un v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,coeff,dotProduct,mulVec]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

include m hd hb coeff in
theorem matrix_energy (x : J → ℂ) :
    0 ≤ star x ⬝ᵥ (D * Q.C F) *ᵥ x ∧
    (x ≠ 0 → 0 < star x ⬝ᵥ (D * Q.C F) *ᵥ x) ∧
    star x ⬝ᵥ (D * Q.C F) *ᵥ x = hodgeEnergy τ n ((τ.bettiIso i).symm (e x)).val := by
  obtain ⟨R,hR,hpos⟩ := τ.positive_lefForm hd i
  obtain ⟨B',hB',he⟩ := τ.bettiIso_cup.exists_lefForm_equiv τ.negative hR
  have eq : τ.bettiIso 2 τ.ω = τ.betti := (τ.bettiIso_apply τ.ω).trans τ.betti_eq.symm
  rw [eq] at hB'
  let u := (τ.bettiIso i).symm (e x)
  have hu := (τ.bettiIso i).apply_symm_apply (e x)
  have hid : star x ⬝ᵥ (D * Q.C F) *ᵥ x = R (τ.realH u) (τ.weilH u) := by
    rw [← mulVec_mulVec,← matrix_val coeff,m.real,m.intertwines,
      hb.unique hB' (fun j hj => cupOp_negative ℂ X j hj)]
    exact (congrArg (fun v => B' (conjH X i v) (τ.bettiIso i (τ.weilH u))) hu.symm).trans
      (by rw [← τ.bettiIso_real,he])
  have pos (h : x ≠ 0) : 0 < star x ⬝ᵥ (D * Q.C F) *ᵥ x := by
    rw [hid]
    exact hpos u ((τ.bettiIso i).symm.map_ne_zero_iff.mpr (e.map_ne_zero_iff.mpr h))
  refine ⟨?_,pos,hid.trans (harm_trace τ hd hR u)⟩
  by_cases hx : x = 0
  · simp [hx]
  exact (pos hx).le

include m hd hb coeff in
theorem positive : (D * Q.C F).PosDef :=
  posDef_dot fun x => (m.matrix_energy hd hb coeff x).2.1

#print axioms matrix_energy
#print axioms positive
end FiberMetric
end AbsoluteHodge.Bridge.Disk.Shore
