module
public import Bridge.CuspVariableCut
public import Bridge.ReadingStokes
public import Bridge.OffCoeff

/-! The weighted primitive is zero off the mask. Its differential
therefore commutes with spread and pullback to the moving fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open CategoryTheory Opposite Finset
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    {ι : Type} [LinearOrder ι] [Fintype ι] (P : ι → LogPole X)
    {R ε : ℝ} (L : LogProfile R ε) (η : Cube ι → Form X)

theorem mix_off {x : X} (off : ∃ i, (P i).r x < L.δ) :
    (mix (fun i => (P i).g L) η).ZeroAt x := by
  intro n q t e h
  rw [mix,eval_sum,eval_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  have z := (coeff_off P L a off).mul (EqAt.refl (η (op a)) x)
  rw [zero_mul] at z
  simpa only [eval_zero] using z e h

#print axioms mix_off
end AbsoluteHodge.Bridge.Disk.Shore.Weights

namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open OAI.NumberTheory.Transcendence Geo Analytic Form
open Disk.Shore Disk.Shore.Compact Disk.Shore.Weights
set_option maxHeartbeats 2100000
variable {A : Type} [CommRing A] {F : Fiber A}
    [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)]
    {Y : Type} [TopologicalSpace Y] [Plots Y]
    {ι : Type} [LinearOrder ι] [Fintype ι]
    (M : F.Mask) (P : ι → LogPole (F.X.pt F.s)) (f : C(Y,F.total.pt F.s))
    (hf : ∀ y, SmoothAt f y) {R ε : ℝ} (L : LogProfile R ε)
    (η : Cube ι → Form (F.X.pt F.s)) (α : Form (F.X.pt F.s))
local notation "π₀" => F.down.an F.s
local notation "π₁" => pullGlobal π₀ (smoothAtAn F.s F.down)
local notation "p₀" => pullGlobal f hf
local notation "v₀" => mix (fun i => LogPole.g (P i) L) η

def Mask.OffComponents (δ : ℝ) : Prop :=
  ∀ y, f y ∉ M.U → ∃ i, (P i).r (π₀ (f y)) < δ

theorem Mask.exact_mix (off : M.OffComponents P f L.δ) :
    d ((p₀) (F.spread M.θ (v₀))) = (p₀) (F.spread M.θ (d (v₀))) := by
  have q : (p₀) (d M.θ * (π₁) (v₀)) = 0 := by
    apply ext_of_eqAt
    intro y _
    apply pull_global_zero hf
    by_cases hy : f y ∈ M.U
    · simpa only [ZeroAt,zero_mul] using (M.locally_constant _ hy).mul
        (EqAt.refl ((π₁) (v₀)) (f y))
    · have z := mix_off P L η (off y hy)
      have z' := pull_global_zero (smoothAtAn F.s F.down) (y := f y) z
      simpa only [ZeroAt,mul_zero] using (EqAt.refl (d M.θ) (f y)).mul z'
  have e : d ((π₁) (v₀)) = (π₁) (d (v₀)) := d_pull _
  have H : d ((p₀) (F.spread M.θ (v₀))) = (p₀) (d (F.spread M.θ (v₀))) := d_pull _
  rw [H,spread,d_mul,M.dt.sign_eq,zpow_zero,one_smul,map_add,q,zero_add,e,spread]

theorem Mask.corrected_mix_class (off : M.OffComponents P f L.δ)
    (ca : d ((p₀) (F.spread M.θ α)) = 0) (i : ℤ) :
    let A' := (p₀) (F.spread M.θ (α - d (v₀)))
    d A' = 0 ∧ cls i A' = cls i ((p₀) (F.spread M.θ α)) := by
  have e : F.spread M.θ (α - d (v₀)) = F.spread M.θ α - F.spread M.θ (d (v₀)) := by
    rw [spread,spread,spread,map_sub,mul_sub]
  dsimp only
  rw [e,map_sub,← M.exact_mix P f hf L η off,map_sub,ca,d_d,sub_zero,
    cls_sub i ca (d_d _),cls_d,sub_zero]
  exact ⟨rfl,rfl⟩

#print axioms Mask.corrected_mix_class
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
