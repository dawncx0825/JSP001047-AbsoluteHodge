module
public import Bridge.CuspFiberEnergy
public import Bridge.CuspLogSupport
import Mathlib.Tactic.Abel

/-! Keep the original Betti representative fixed. A variable primitive
whose cutoff vanishes near the boundary gives an exact correction on
the moving fiber, provided the moving fiber is near the pole wherever
the product mask is nonconstant. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open OAI.NumberTheory.Transcendence Geo Analytic Form
open Disk.Shore Disk.Shore.Compact
set_option maxHeartbeats 3200000
variable {A : Type} [CommRing A] {F : Fiber A}
    [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)]
    {Y : Type} [TopologicalSpace Y] [Plots Y]
    (M : F.Mask) (P : LogPole (F.X.pt F.s)) (f : C(Y,F.total.pt F.s))
    (hf : ∀ y, SmoothAt f y) {R ε : ℝ} (L : LogProfile R ε)
    (h a : Form (F.X.pt F.s))
local notation "π₀" => F.down.an F.s
local notation "π₁" => pullGlobal π₀ (smoothAtAn F.s F.down)
local notation "p₀" => pullGlobal f hf

def Mask.OffPole (δ : ℝ) : Prop :=
  ∀ y, f y ∉ M.U → P.r (π₀ (f y)) ≤ δ

theorem Mask.exact_correction (off : M.OffPole P f L.δ) :
    d ((p₀) (F.spread M.θ (P.g L * h))) =
      (p₀) (F.spread M.θ (d (P.g L * h))) := by
  let v := P.g L * h
  have q : (p₀) (d M.θ * (π₁) v) = 0 := by
    apply ext_of_eqAt
    intro y _
    apply pull_global_zero hf
    by_cases hy : f y ∈ M.U
    · simpa only [ZeroAt,zero_mul] using (M.locally_constant _ hy).mul
        (EqAt.refl ((π₁) v) (f y))
    · have z : v.ZeroAt (π₀ (f y)) := by
        simpa only [v,ZeroAt,zero_mul] using (P.g_support L (off y hy)).mul
          (EqAt.refl h (π₀ (f y)))
      have z' := pull_global_zero (smoothAtAn F.s F.down) (y := f y) z
      simpa only [ZeroAt,mul_zero] using (EqAt.refl (d M.θ) (f y)).mul z'
  have e : d ((π₁) v) = (π₁) (d v) := d_pull _
  have H : d ((p₀) (F.spread M.θ v)) = (p₀) (d (F.spread M.θ v)) := d_pull _
  change d ((p₀) (F.spread M.θ v)) = (p₀) (F.spread M.θ (d v))
  rw [H,spread,d_mul,M.dt.sign_eq,zpow_zero,one_smul,map_add,q,zero_add,e,spread]

theorem Mask.corrected_class (off : M.OffPole P f L.δ)
    (ca : d ((p₀) (F.spread M.θ a)) = 0) (i : ℤ) :
    let A' := (p₀) (F.spread M.θ (a + d (P.g L * h)))
    d A' = 0 ∧ cls i A' = cls i ((p₀) (F.spread M.θ a)) := by
  have e : F.spread M.θ (a + d (P.g L * h)) =
      F.spread M.θ a + F.spread M.θ (d (P.g L * h)) := by
    rw [spread,spread,spread,map_add,mul_add]
  dsimp only
  rw [e,map_add,← M.exact_correction P f hf L h off,map_add,ca,d_d,add_zero,
    cls_add i ca (d_d _),cls_d,add_zero]
  exact ⟨rfl,rfl⟩

theorem pole_defect (ha : ∀ x, P.r x ≤ R → a.ZeroAt x) :
    a + d (P.g L * h) - P.g L * (a + d h) = d (P.g L) * h := by
  have e : P.g L * a = a := by
    apply ext_of_eqAt
    intro x _
    rcases le_total R (P.r x) with hx|hx
    · simpa only [one_mul] using (P.g_outer L hx).mul (EqAt.refl a x)
    · exact ((EqAt.refl (P.g L) x).mul (ha _ hx)).trans
        (by rw [mul_zero]; exact (ha _ hx).symm)
  rw [d_mul,(P.g_degree L).sign_eq,zpow_zero,one_smul,mul_add,e]
  abel

#print axioms Mask.corrected_class
#print axioms pole_defect
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
