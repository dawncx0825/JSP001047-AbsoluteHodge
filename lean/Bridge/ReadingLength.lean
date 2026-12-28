module
public import Bridge.ReadingPositive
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


def LengthControl (D : Mat J) (Q : Pairing J) (c : ℝ) : Prop :=
  ∀ G, Q.Positive G → (D * Q.C G).PosDef → ∀ x : J → ℂ,
      Q.lengthSq G x ≤ c * ‖star x ⬝ᵥ (D * Q.C G) *ᵥ x‖

theorem length_control (D : Mat J) (Q : Pairing J) :
    ∃ c, 0 < c ∧ LengthControl D Q c := fixed_bound D Q

namespace FiberMetric
variable {τ} {e : (J → ℂ) ≃ₗ[ℂ] cohom ℂ X i} {n : ℕ}
    (m : FiberMetric τ Q F a i e) (hd : PureDim X n)
    {B : cohom ℂ X i →ₗ[ℂ] cohom ℂ X i →ₗ[ℂ] ℂ}
    (hb : (cupOp ℂ X).LefForm n τ.betti i B)
    {D : Mat J} (coeff : ∀ j k, B (e (Pi.single j 1)) (e (Pi.single k 1)) = D j k)
    {c : ℝ} (pos : 0 < c) (bound : LengthControl D Q c)
include m hd hb coeff pos bound

theorem length_le (x : J → ℂ) {u : τ.harm i} (eq : e x = τ.bettiIso i u) :
    Q.lengthSq F x ≤ c * (hodgeEnergy τ n u.val).re := by
  have t := bound F m.anti.1 (m.positive hd hb coeff) x
  have h := m.matrix_energy hd hb coeff x
  have s : star x ⬝ᵥ (D * Q.C F) *ᵥ x = hodgeEnergy τ n u.val := by
    simpa only [eq,LinearEquiv.symm_apply_apply] using h.2.2
  rw [← s]
  refine t.trans (mul_le_mul_of_nonneg_left ?_ pos.le)
  let z := star x ⬝ᵥ (D * Q.C F) *ᵥ x
  have ez : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h.1.2.symm
  exact le_of_eq ((congrArg (fun a : ℂ => ‖a‖) ez).trans
    ((Complex.norm_real _).trans (Real.norm_of_nonneg h.1.1)))

theorem approximation (x : J → ℂ) {α β : Form X} {p : ℤ} (da : α.HasDeg i)
    (ca : d α = 0) (db : β.HasDeg i) (fb : β.IsFil p)
    (read : (restrictSmooth ℂ X).H i (e x) = integralClass i α) :
    ∃ y ∈ F (p-a), Q.lengthSq F (x-y) ≤ c * (hodgeEnergy τ n (α-β)).re := by
  let u : τ.harm i := ⟨τ.P α,τ.mem_harm.mpr ⟨τ.P_deg da,τ.P_mem _⟩⟩
  let v : τ.harm i := ⟨τ.P β,τ.mem_harm.mpr ⟨τ.P_deg db,τ.P_mem _⟩⟩
  refine ⟨_,m.filtered p v (project_filtered τ fb),?_⟩
  have h : e x = τ.bettiIso i u := by
    rw [(eq_drIso_cls_iff ca _).mpr read,τ.bettiIso_apply]
    exact congrArg _ (τ.cls_P i ca).symm
  have eq : e (x - e.symm (τ.bettiIso i v)) = τ.bettiIso i (u-v) := by
    rw [map_sub,h,LinearEquiv.apply_symm_apply,map_sub]
  refine (m.length_le hd hb coeff pos bound _ eq).trans (mul_le_mul_of_nonneg_left ?_ pos.le)
  change (hodgeEnergy τ n (τ.P α - τ.P β)).re ≤ _
  rw [← map_sub]
  exact (energy_contraction τ n (α-β)).1

theorem exact_bound (x : J → ℂ) {α : Form X} (da : α.HasDeg i)
    (ca : d α = 0) (read : (restrictSmooth ℂ X).H i (e x) = integralClass i α) :
    Q.lengthSq F x ≤ c * (hodgeEnergy τ n α).re := by
  let u : τ.harm i := ⟨τ.P α,τ.mem_harm.mpr ⟨τ.P_deg da,τ.P_mem _⟩⟩
  have h : e x = τ.bettiIso i u := by
    rw [(eq_drIso_cls_iff ca _).mpr read,τ.bettiIso_apply]
    exact congrArg _ (τ.cls_P i ca).symm
  exact (m.length_le hd hb coeff pos bound _ h).trans
    (mul_le_mul_of_nonneg_left (energy_contraction τ n α).1 pos.le)

#print axioms approximation
#print axioms exact_bound
end FiberMetric
end AbsoluteHodge.Bridge.Disk.Shore
