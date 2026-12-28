module
public import Bridge.CuspLogCurvature

/-! A smooth nonnegative defining function whose logarithmic complex
Hessian extends to a smooth two-form. The property is preserved under
arbitrary holomorphic pullback, even across the zero locus. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Form Kahler Set
open TopologicalSpace (Opens)
open Complex (I)
set_option maxHeartbeats 2000000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y]

structure LogPole (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] where
  r : X → ℝ
  sm : ∀ x, SmoothAt (fun y => (r y : ℂ)) x
  nn : ∀ x, 0 ≤ r x
  U : Opens X
  open_iff : ∀ x, x ∈ U ↔ r x ≠ 0
  Ω : Form X
  deg : Ω.HasDeg 2
  curv : restr (show U ≤ ⊤ from le_top) Ω =
    logCurv (fun y => (r y : ℂ)) (fun x _ => sm x)
      (fun x h => Complex.ofReal_ne_zero.mpr ((open_iff x).mp h))

namespace LogPole
variable (P : LogPole X)
def pull (f : Y → X) (hf : ∀ x, HolAt f x) : LogPole Y := by
  let V : Opens Y := ⟨f ⁻¹' (P.U : Set X),
    P.U.isOpen.preimage (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)⟩
  have sm : SmoothOn f (⊤ : Opens Y) := fun x _ => (hf x).smoothAt
  have toU : MapsTo f V P.U := fun _ h => h
  have m : MapsTo f (⊤ : Opens Y) (⊤ : Opens X) := fun _ _ => trivial
  refine ⟨P.r ∘ f,fun y => (P.sm (f y)).comp (hf y).smoothAt,fun y => P.nn (f y),
    V,fun y => P.open_iff (f y),Form.pull f sm m P.Ω,P.deg.pull sm m,?_⟩
  rw [restr_pull,← pull_restr (mf := toU) (le_top : P.U ≤ ⊤),P.curv]
  unfold logCurv Form.weil
  rw [← d_pull,← twist_pull (fun y _ => hf y)]
  exact congrArg (fun v : Form Y V => d (twist I (-I) v))
    (pull_dlog (g := f) (hg := fun y _ => (hf y).smoothAt) (mg := toU)
      (a := fun y => (P.r y : ℂ)) (fun y _ => P.sm y)
      (fun y h => Complex.ofReal_ne_zero.mpr ((P.open_iff y).mp h)))

#print axioms pull
end LogPole
end AbsoluteHodge.Bridge.Disk.Shore
