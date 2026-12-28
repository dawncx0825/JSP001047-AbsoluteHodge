module
public import Bridge.CuspHarmonicTrace
/-! Compare the algebraic Lefschetz form to the geometric error on any
smooth projective fibre, without connectedness. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence
open Analytic Form Kahler Betti Geo Groups MumfordTate Cell
open AlgebraicGeometry TopologicalSpace
open scoped ComplexOrder
set_option maxHeartbeats 2200000

section
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [CompactSpace X] [MetrizableSpace X] (τ : KForm X)

theorem project_product (g : τ.harm 0) (α : Form X) :
    τ.P (g.val * α) = g.val * τ.P α := by
  have d₀ (β : Form X) : d (g.val * β) = g.val * d β := by
    rw [d_mul,τ.harm_closed,(τ.harm_deg g).sign_eq,zpow_zero,one_smul,zero_mul,zero_add]
  have δ₀ (β : Form X) : τ.δ (g.val * β) = g.val * τ.δ β := by
    apply τ.S.injective
    rw [τ.S_δ,τ.S_mul_deg_zero (τ.harm_deg g),τ.S_mul_deg_zero (τ.harm_deg g),
      τ.S_δ,d₀,mul_neg]
  apply τ.P_comm (LinearMap.mulLeft ℂ g.val) _ α
  intro β
  change τ.lap (g.val * β) = g.val * τ.lap β
  rw [τ.lap_apply,τ.lap_apply,d₀,δ₀,δ₀,d₀,mul_add]

theorem energy_contraction (n : ℕ) (α : Form X) :
    hodgeEnergy τ n (τ.P α) ≤ hodgeEnergy τ n α := by
  apply Finset.sum_le_sum
  intro j _
  rw [←project_product]
  exact mul_le_mul_of_nonneg_left (project_contraction τ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
end

variable [DrCmp] [Mixed] [SmoothResolution] [FilteredComparison] [AnRegular]
    {k : Type} [Field k] {s : k →+* ℂ} {X : SchFT k}
    [Smooth X.π] [IsProjective X.π]
    [CManifold (X.pt (Sp.pt s))] [CompactSpace (X.pt (Sp.pt s))]
    [MetrizableSpace (X.pt (Sp.pt s))] {p i : ℤ} {n : ℕ}
local notation "Y₀" => X.pt (Sp.pt s)

theorem projected_lefschetz_error (τ : KForm Y₀) (hd : PureDim Y₀ n)
    {C : ∀ i, Module.End ℂ (cohom ℂ Y₀ i)} (hc : IsWeil Y₀ C)
    {B : cohom ℂ Y₀ i →ₗ[ℂ] cohom ℂ Y₀ i →ₗ[ℂ] ℂ}
    (hb : (cupOp ℂ Y₀).LefForm n τ.betti i B)
    (α β : Form Y₀) (da : α.HasDeg i) (ca : d α = 0) (db : β.HasDeg i) (fb : IsFil β p) :
    ∃ v ∈ (single X).F s i p,
      let z := drIso Y₀ i (cls i α) - singleB (Sp.pt s) ℂ i X v
      B (conjH Y₀ i z) (C i z) ≤ hodgeEnergy τ n (α - β) := by
  let a : τ.harm i := ⟨τ.P α, τ.mem_harm.mpr ⟨τ.P_deg da,τ.P_mem _⟩⟩
  let b : τ.harm i := ⟨τ.P β, τ.mem_harm.mpr ⟨τ.P_deg db,τ.P_mem _⟩⟩
  let e := singleB (Sp.pt s) ℂ i X
  refine ⟨e.symm (τ.bettiIso i b),?_,?_⟩
  · apply Cell.mem_F_of_integralClass (project_filtered τ fb) (τ.harm_closed b)
    rw [show singleB (Sp.pt s) ℂ i X = e by rfl, e.apply_symm_apply, τ.bettiIso_apply]
    exact restrictSmooth_drIso_cls _ (τ.harm_closed b)
  · have ha : drIso Y₀ i (cls i α) = τ.bettiIso i a := by
      rw [τ.bettiIso_apply]
      exact congrArg _ (τ.cls_P i ca).symm
    dsimp only
    rw [show singleB (Sp.pt s) ℂ i X = e by rfl, e.apply_symm_apply, ha,
      ←map_sub,betti_trace τ hd hc hb,LinearEquiv.symm_apply_apply]
    change hodgeEnergy τ n (τ.P α - τ.P β) ≤ _
    rw [←map_sub]
    exact energy_contraction τ n (α - β)

#print axioms project_product
#print axioms energy_contraction
#print axioms projected_lefschetz_error
end AbsoluteHodge.Bridge.Disk.Shore
