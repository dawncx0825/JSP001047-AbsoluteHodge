module
public import Bridge.ReadingMetric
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

structure FiberMetric (τ : KForm X) (Q : Pairing J) (F : Filtration J)
    (a i : ℤ) (e : (J → ℂ) ≃ₗ[ℂ] cohom ℂ X i) : Prop where
  even : 2*a = i
  anti : Antipodal Q 0 F
  real : ∀ v, e (star v) = conjH X i (e v)
  filtered : ∀ p (b : τ.harm i), b.val.IsFil p → e.symm (τ.bettiIso i b) ∈ F (p-a)

variable {τ} {e : (J → ℂ) ≃ₗ[ℂ] cohom ℂ X i}
    (m : FiberMetric τ Q F a i e)
namespace FiberMetric
include m

theorem on_harm (u : τ.harm i) :
    e.symm (τ.bettiIso i (τ.weilH u)) = Q.C F *ᵥ (e.symm (τ.bettiIso i u)) := by
  induction u using KForm.induction_type with
  | add u v h k => rw [map_add,map_add,map_add,h,k,map_add,map_add,mulVec_add]
  | type u p q h t =>
    let w := e.symm (τ.bettiIso i u)
    have hc : star w = e.symm (τ.bettiIso i (τ.realH u)) := by
      apply e.injective
      simp only [m.real,w,LinearEquiv.apply_symm_apply,τ.bettiIso_real]
    have ed := m.even
    have g := (m.anti.1.proj_gr (p-a)).fix w
      ⟨m.filtered p u t.isFil,(m.anti.2 (p-a+1) w).mp (by
        rw [hc,show 0-(p-a+1)+1=q-a by omega]
        exact m.filtered q (τ.realH u) t.bar.isFil)⟩
    have hs : Complex.I ^ (p-q) = (-1:ℂ)^(p-a) := by
      rw [show p-q = 2*(p-a) by omega,_root_.zpow_mul,show Complex.I^(2:ℤ) = -1 by norm_num]
    rw [τ.weilH_of_type u t,map_smul,map_smul,hs]
    change _ = Q.C F *ᵥ w
    conv_rhs => rw [← g,mulVec_mulVec,m.anti.1.C_mul_gr,smul_mulVec,g]

theorem intertwines (v : J → ℂ) :
    e (Q.C F *ᵥ v) = τ.bettiIso i (τ.weilH ((τ.bettiIso i).symm (e v))) := by
  apply e.symm.injective
  simp only [m.on_harm,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]

#print axioms on_harm
#print axioms intertwines
end FiberMetric
end AbsoluteHodge.Bridge.Disk.Shore
