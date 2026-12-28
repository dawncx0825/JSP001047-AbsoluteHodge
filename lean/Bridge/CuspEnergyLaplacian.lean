module
public import Bridge.CuspEnergyLower

/-! For a real logarithmic potential the scalar Laplacian is controlled
by its complex Hessian. This is a direct consequence of the Kähler
identity and the trace estimate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module
open scoped ComplexOrder
set_option maxHeartbeats 2400000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {v : Form X} {i : ℤ}

theorem weil_degree (hv : v.HasDeg i) : (weilForm v).HasDeg i := by
  refine hasDeg_of_chart fun n e y hy => ?_
  rw [eval_weilForm e hy.1,weil_def]
  exact (hv.eval ..).pull _

theorem weil_scalar (hv : v.HasDeg 0) : weilForm v = v := by
  refine form_ext fun e y hy => ?_
  rw [eval_weilForm e hy,hv.eval_deg_zero (e.symm.smoothAt hy),
    Algebra.algebraMap_eq_smul_one,map_smul,map_one]

variable [CompactSpace X] (τ : KForm X)

theorem delta_one_form (hv : v.HasDeg 1) : τ.δ v = τ.Λ (d (weilForm v)) := by
  have h := τ.δ_weil (weilForm v)
  have h1 := weil_degree hv
  have z := (τ.Λ_deg h1).eq_zero_of_neg (by decide)
  have t : (τ.Λ (d (weilForm v))).HasDeg 0 := τ.Λ_deg h1.d
  rw [weilForm_sq,hv.sign_eq,zpow_one,neg_one_smul,map_neg,z,map_zero,sub_zero,
    weil_scalar t,neg_inj] at h
  exact h

theorem delta_zero (hv : v.HasDeg 1) : (τ.δ v).HasDeg 0 := by
  rw [delta_one_form τ hv]
  exact τ.Λ_deg (weil_degree hv).d

variable [CompactSpace Y] {Ω : Form X} {a : Form Y} {C : ℝ} {s : ℕ}
    (f : Y → X) (hf : HolImmersion f)
local notation "ρ" => τ.pull f hf
local notation "P₀" => pullGlobal f (fun y => RegAt.smoothAt (hf.holAt y))

theorem trace_bound (hd : PureDim Y s) (dΩ : Ω.HasDeg 2)
    (h : ∀ x, BoundedAt τ Ω C x) (da : a.HasDeg 1) {y : Y}
    (eq : (d (weilForm a)).EqAt ((P₀) Ω) y) :
    ‖((ρ).δ a).value y‖ ≤ ((2*s : ℕ):ℝ) * ((((2*s : ℕ):ℝ)^2 * C) + 1) := by
  obtain ⟨e,he⟩ := hd y
  obtain ⟨b,hb⟩ := exists_paired (Cn s)
  have p := e.map_source he
  have dd : Ω.HasDeg (2:ℕ) := dΩ
  have hh := density_in_chart f hf e b hb p dd (h _)
  let K := ((2*s : ℕ):ℝ)^2 * C
  have heq : (d (weilForm a)).eval e.symm (e y) = ((P₀) Ω).eval e.symm (e y) :=
    (eqAt_chart e he).mp eq
  rw [delta_one_form (ρ) da]
  have dp : ((P₀) Ω).HasDeg 2 := dΩ.pull (f := f) (fun y _ => (hf.holAt y).smoothAt) (fun _ _ => trivial)
  have hh' := density_lower_bound ((ρ).positive e p) hb (C := K)
    (x := ((P₀) Ω).eval e.symm (e y)) (dp.eval _ _) (by
      unfold K
      rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
      exact hh)
  rw [← heq,← (ρ).eval_Λ e p,aug_eval _ (e.symm.smoothAt p),e.left_inv he,
    real_dim,cn_dim] at hh'
  exact hh'

#print axioms delta_one_form
#print axioms trace_bound
end AbsoluteHodge.Bridge.Disk.Shore
