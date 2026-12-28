module
public import Bridge.CuspHarmonicFlag
import all OAI.NumberTheory.Transcendence.Geo.Kahler.Harmonic

/-! Upgrade the positivity proof in OpenAI/math Geo/Kahler/Harmonic.lean
to an exact norm formula, including disconnected fibres. The right hand
side is a sum indexed by an orthonormal basis in degree zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence
open Analytic Form Kahler Betti Module TopologicalSpace
set_option maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [CompactSpace X] [MetrizableSpace X] (τ : KForm X) {s : ℕ} {i : ℤ}

def zeroBasis (τ : KForm X) :=
  letI := τ.normed
  letI := τ.ips
  stdOrthonormalBasis ℂ (τ.harm 0)

def hodgeEnergy (τ : KForm X) (s : ℕ) (α : Form X) : ℂ :=
  ∑ j, (s.factorial : ℂ)⁻¹ *
    τ.metric ((zeroBasis τ j).val * α) ((zeroBasis τ j).val * α)

theorem harm_trace (hd : PureDim X s)
    {B : τ.harm i →ₗ[ℂ] τ.harm i →ₗ[ℂ] ℂ}
    (hb : τ.cup.LefForm s τ.ω i B) (x : τ.harm i) :
    B (τ.realH x) (τ.weilH x) = hodgeEnergy τ s x.val := by
  let L := τ.hardLefschetz hd
  have h₀ : τ.cup.LefForm s τ.ω i (L.form (τ.weylH hd rfl)) :=
    ⟨L,_,τ.weyl hd,rfl⟩
  rw [hb.unique h₀ τ.negative,L.form_apply,←map_zsmul]
  generalize hv : CupOp.sign i • (_ : τ.harm (2*(s:ℤ))) = v
  obtain ⟨g,rfl⟩ := (L.bijective s (j := 0) (by omega) (by omega)).2 v
  rw [L.volTrace_powMul]
  have e : τ.form ^ s * g.val = τ.P (reverseForm (bar x.val) * τ.S x.val) := by
    have h := congrArg Subtype.val hv.symm
    rw [τ.powMul_ω, τ.L_pow, Submodule.coe_smul_of_tower,
      τ.cup_val, τ.weylH_val, τ.weilH_val, ← map_zsmul] at h
    rw [h, ← τ.product_weyl (τ.harm_deg x)]
    rfl
  letI := τ.normed
  letI := τ.ips
  rw [LinearMap.trace_eq_sum_inner _ (zeroBasis τ)]
  exact Finset.sum_congr rfl fun j _ => τ.metric_diag hd x g e (zeroBasis τ j)

theorem betti_trace [DrCmp] (hd : PureDim X s)
    {C : ∀ i, Module.End ℂ (cohom ℂ X i)} (hc : IsWeil X C)
    {B : cohom ℂ X i →ₗ[ℂ] cohom ℂ X i →ₗ[ℂ] ℂ}
    (hb : (cupOp ℂ X).LefForm s τ.betti i B) (v : cohom ℂ X i) :
    B (conjH X i v) (C i v) = hodgeEnergy τ s ((τ.bettiIso i).symm v).val := by
  obtain ⟨A,hA,_⟩ := τ.positive_lefForm hd i
  obtain ⟨B',hB',he⟩ := τ.bettiIso_cup.exists_lefForm_equiv τ.negative hA
  have eq : τ.bettiIso 2 τ.ω = τ.betti := (τ.bettiIso_apply τ.ω).trans τ.betti_eq.symm
  rw [eq] at hB'
  obtain ⟨x,rfl⟩ := (τ.bettiIso i).surjective v
  rw [hb.unique hB' (fun j hj => cupOp_negative ℂ X j hj),←τ.bettiIso_real,
    ←τ.bettiIso_weil hc,he,LinearEquiv.symm_apply_apply]
  exact harm_trace τ hd hA x

#print axioms harm_trace
#print axioms betti_trace
end AbsoluteHodge.Bridge.Disk.Shore
