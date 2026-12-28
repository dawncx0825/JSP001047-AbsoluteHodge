module
public import Bridge.CuspSNCDisappear
public import Bridge.CuspSNCKBound
public import Bridge.CuspSNCSmall
import Mathlib.Tactic.Abel

/-! Local cancellation for a piece of a partition of unity. The only
remaining terms involve the homotopy operators on two fixed forms. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Metric Topology
open Compact Window
set_option maxHeartbeats 3000000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] (P : LogPole X)
    {γ θ : Form X} {I : Type} [Fintype I] {n : ℕ} {e : Chart X (Block I n)}
    (W : Window (blockMotion I n) e) {u : ℝ}
    (pu : 0 < u) (hu : u ≤ W.δ)
local notation "H₀" => W.hom pu hu

theorem local_cancel (A : Adapted P γ e) (ht : θ.HasDeg 0) {v : Form X}
    (ev : ∀ y, v.EqAt (restr (show W.U ≤ ⊤ from le_top) θ * (H₀).K γ) y)
    {m : ℕ} {p : Cn m → X} {x} (hp : Analytic.Tests W.U p x)
    {i} (hi : ‖(e (p x)).1 i‖ < u) :
    (θ * γ + d v).eval p x =
      (d θ).eval p x * ((H₀).K γ).eval p x - θ.eval p x * ((H₀).K (d γ)).eval p x := by
  have e1 := (finish_zero P γ W A pu hu hp.mem hi).eval_eq_zero (p := p) (t := x)
  have e0 : ((H₀).atTime left_mem_uIcc γ).eval p x = γ.eval p x := by
    rw [Cylinder.atTime,eval_pull hp]
    exact γ.eval_congr (hp.eventually.mono fun y hy => W.start _ hy.mem)
  have eq := congrArg (fun a : Form X W.U => a.eval p x) ((H₀).K_d γ)
  rw [eval_add,eval_sub,e1,e0] at eq
  have dv := eqAt_d (Eventually.of_forall ev) (show p x ∈ (⊤ : TopologicalSpace.Opens X)
    from trivial) hp.mem
  have dK := eq_sub_of_add_eq' eq
  rw [eval_add,dv.eval,d_mul,(ht.restr _).sign_eq,zpow_zero,one_smul,d_restr,
    eval_add,eval_mul,eval_mul,eval_mul,eval_restr hp,eval_restr hp,dK,mul_sub,mul_sub,mul_zero]
  abel

#print axioms local_cancel
end AbsoluteHodge.Bridge.Disk.Shore.SNC
