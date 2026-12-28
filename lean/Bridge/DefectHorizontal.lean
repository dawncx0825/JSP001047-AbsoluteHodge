module
public import Bridge.HodgePropagateSheet
public import Bridge.DefectUniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project

/-! The étale sheet argument with Griffiths transversality retained. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

open Common CategoryTheory
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {A R : Type} [CommRing A] [CommRing R] {U : Set ℂ}
  {X : QP R} (hX : X.Proj) (σ : Param R U)

def Horizontal (X : QP R) (σ : Param R U) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : ∀ w : U, X.B (σ w) ℂ →ₗ[ℂ] E)
    (_ : ∀ a b (q : Path a b) x, L b (X.motion σ ℂ q x) = L a x)
    (z : U) (p : ℤ) v, v ∈ L z '' ((X.scene (σ z)).step p) →
      ∃ f : ℂ → E, f z = v ∧ AnalyticAt ℂ f (z:ℂ) ∧
        (∀ᶠ w : U in 𝓝 z, f w ∈ L w '' ((X.scene (σ w)).step p)) ∧
        deriv f (z:ℂ) ∈ L z '' ((X.scene (σ z)).step (p-1))

include hX in
theorem Horizontal.pull {Y : QP R} (hY : Y.Proj) (g : X ⟶ Y)
    (sur : ∀ w : U, Function.Surjective (g.B (σ w) ℂ))
    (h : Horizontal Y σ) : Horizontal X σ := by
  intro E _ _ L hL z p v hv
  let M (w : U) : Y.B (σ w) ℂ →ₗ[ℂ] E := L w ∘ₗ ((g.B_linear (σ w) ℂ ℂ).map)
  have eq (p : ℤ) (w : U) (x : E) :
      x ∈ M w '' ((Y.scene (σ w)).step p) ↔ x ∈ L w '' ((X.scene (σ w)).step p) := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,(step_iff _ _ _ hX _).mpr ((QP.MH_pull g _).f _ ((step_iff _ _ _ hY _).mp hy)),rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨u,rfl⟩ := sur w y
      have strict := (QP.MH_pull g (σ w)).strict (Y.MH_good _) (X.MH_good _) (_root_.map_add _)
      obtain ⟨a,ha,ea⟩ := strict.lifts_f p u ((step_iff _ _ _ hX _).mp hy)
      exact ⟨a,(step_iff _ _ _ hY _).mpr ha,congrArg (L w) ea⟩
  have par (a b : U) (q : Path a b) (x) : M b (Y.motion σ ℂ q x) = M a x := by
    have he := (hX.woven.threaded σ).motionQ_natural (hY.woven.threaded σ) ℂ g (.mk q) x
    exact (congrArg (L b) he.symm).trans (hL a b q _)
  obtain ⟨f,e,a,b,d⟩ := h M par z p v ((eq p z v).mpr hv)
  exact ⟨f,e,a,b.mono fun w hw => (eq p w _).mp hw, (eq (p-1) z _).mp d⟩

include hX in
theorem horizontal_sheet (b : A →+* R) (hb : b.IsEtCover) (hU : IsOpen U)
    (ha : (σ.pre b).OnLine) : Horizontal X σ := by
  let Y := X.restrict b hb.etale.smooth_ET
  have hY : Y.Proj := restrict_proj b hb hX
  apply Horizontal.pull hX σ (hY.bc b) (X.restrictIncl b hb.etale.smooth_ET)
    (fun w => sheet_surj b hb hX (σ w))
  change Horizontal Y (σ.pre b)
  exact hY.gm hU ha

end AbsoluteHodge.Bridge.Disk
