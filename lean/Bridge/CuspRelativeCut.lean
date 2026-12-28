module
import Mathlib.Tactic.Abel

public import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSupport
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFil
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-! Compact representatives on the complement.  The cutoff consumes
a primitive near the divisor and a filtered form agreeing with it there
pointwise. The precise defect is supported on the transition region. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Set
open TopologicalSpace (Opens)
set_option maxHeartbeats 1800000
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    {i p : ℤ} {f : C(D,X)} {hf : ∀ x, SmoothAt f x}
    {α γ φ θ : Form X} {β : Form D}

/-- Change a representative by an honest relative coboundary. -/
theorem shift_relative (i : ℤ) (hα : d α = 0) (hβ : pullGlobal f hf α = d β)
    (γ : Form X) :
    relIntegralClass f hf i (α - d γ) (β - pullGlobal f hf γ) =
      relIntegralClass f hf i α β := by
  have h : d (α - d γ) = 0 := by rw [map_sub,hα,d_d,sub_zero]
  have g : pullGlobal f hf (α - d γ) = d (β - pullGlobal f hf γ) := by
    rw [map_sub,map_sub,hβ]
    exact congrArg (d β - ·)
      (d_pull (U := ⊤) (V := ⊤) (f := f) (hf := fun x _ => hf x) (mf := fun _ _ => trivial) γ).symm
  rw [← relIntegration_cls i h g, ← relIntegration_cls i hα hβ]
  apply congrArg ((relIntegration f hf).H i)
  let y := relTerm f hf (i-1) γ 0
  have e : relTerm f hf i (α - d γ) (β - pullGlobal f hf γ) =
      relTerm f hf i α β - (relCx f hf).d (sub_add_cancel i 1) y := by
    dsimp only [y]
    rw [d_relTerm,map_zero,sub_zero]
    exact Cx.fiber.ext (map_sub (term i) _ _) (map_sub (term (i-1)) _ _)
  rw [relCls,e,Cx.cl_sub (cycle_relTerm i hα hβ) (Cx.cycle_d _ _),Cx.cl_d,sub_zero]
  rfl

def cutForm (θ α γ : Form X) := α - d (θ * γ)
def filteredCut (θ α φ : Form X) := α - (d θ * φ + θ * α)

theorem cut_closed (hα : d α = 0) : d (cutForm θ α γ) = 0 := by
  rw [cutForm,map_sub,hα,d_d,sub_zero]

theorem cut_degree (ha : α.HasDeg i) (hg : γ.HasDeg (i-1)) (ht : θ.HasDeg 0) :
    (cutForm θ α γ).HasDeg i :=
  ha.sub (by simpa only [zero_add,sub_add_cancel] using (ht.mul hg).d)

theorem filteredCut_degree (ha : α.HasDeg i) (hφ : φ.HasDeg (i-1)) (ht : θ.HasDeg 0) :
    (filteredCut θ α φ).HasDeg i := by
  apply ha.sub
  have e : 0 + (1 : ℤ) + (i-1) = i := by omega
  exact (show (d θ * φ).HasDeg i by simpa only [e] using ht.d.mul hφ).add
    (by simpa only [zero_add] using ht.mul ha)

theorem filteredCut_flag (ha : α.IsFil p) (hφ : φ.IsFil p) :
    (filteredCut θ α φ).IsFil p :=
  ha.sub ((hφ.mul_left _).add (ha.mul_left _))

theorem cut_relative (i : ℤ) (hα : d α = 0) (hβ : pullGlobal f hf α = d β)
    (hg : pullGlobal f hf γ = β) (ht : pullGlobal f hf θ = 1) :
    relIntegralClass f hf i (cutForm θ α γ) 0 = relIntegralClass f hf i α β := by
  simpa only [cutForm,map_mul,ht,hg,one_mul,sub_self] using shift_relative i hα hβ (θ * γ)

theorem cut_defect (ht : θ.HasDeg 0) (hg : θ * d γ = θ * α) :
    cutForm θ α γ - filteredCut θ α φ = d θ * (φ - γ) := by
  rw [cutForm,filteredCut,d_mul,ht.sign_eq,zpow_zero,one_smul,hg,mul_sub]
  abel

theorem cut_vanish {x : X} (hg : (d γ).EqAt α x)
    (ht : ∀ᶠ y in 𝓝 x, θ.EqAt (1 : Form X) y) :
    (cutForm θ α γ).ZeroAt x ∧ (filteredCut θ α φ).ZeroAt x := by
  have h := ht.self_of_nhds
  have dh : (d θ).ZeroAt x := by
    simpa only [d_one] using (eqAt_d ht trivial trivial)
  have du : (d (θ * γ)).EqAt (d γ) x := by
    simpa only [one_mul] using
      (eqAt_d (ht.mono fun y hy => hy.mul (EqAt.refl γ y)) trivial trivial)
  constructor
  · simpa only [cutForm,sub_self] using (EqAt.refl α x).sub (du.trans hg)
  · simpa only [filteredCut,zero_mul,one_mul,zero_add,sub_self] using
      (EqAt.refl α x).sub ((dh.mul (EqAt.refl φ x)).add (h.mul (EqAt.refl α x)))

#print axioms cut_relative
#print axioms cut_defect
#print axioms cut_vanish
end AbsoluteHodge.Bridge.Disk.Shore.Compact
