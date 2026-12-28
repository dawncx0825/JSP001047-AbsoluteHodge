module
public import Bridge.HodgePropagateSheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project

/-! Gauss–Manin variation for a single étale sheet. The projection to
that sheet is parallel, and is strictly surjective on every Hodge cut. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

open Common CategoryTheory
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {A R : Type} [CommRing A] [CommRing R] {U : Set ℂ}
  {X : QP R} (hX : X.Proj) (σ : Param R U)

include hX in
theorem Varies.pull {Y : QP R} (hY : Y.Proj) (g : X ⟶ Y)
    (sur : ∀ w : U, Function.Surjective (g.B (σ w) ℂ))
    (h : Varies Y σ) : Varies X σ := by
  intro E _ _ L hL z p v hv
  let M (w : U) : Y.B (σ w) ℂ →ₗ[ℂ] E := L w ∘ₗ ((g.B_linear (σ w) ℂ ℂ).map)
  have eq (w : U) (x : E) :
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
  obtain ⟨f,e,a,b⟩ := h M par z p v ((eq z v).mpr hv)
  exact ⟨f,e,a,b.mono fun w hw => (eq w _).mp hw⟩

include hX in
theorem varies_sheet (b : A →+* R) (hb : b.IsEtCover) (hU : IsOpen U)
    (ha : (σ.pre b).OnLine) : Varies X σ := by
  let Y := X.restrict b hb.etale.smooth_ET
  have hY : Y.Proj := restrict_proj b hb hX
  apply Varies.pull hX σ (hY.bc b) (X.restrictIncl b hb.etale.smooth_ET)
    (fun w => sheet_surj b hb hX (σ w))
  change Varies Y (σ.pre b)
  intro E _ _ L hL z p v hv
  obtain ⟨f,e,a,c,_⟩ := hY.gm hU ha L hL z p v hv
  exact ⟨f,e,a,c⟩

end AbsoluteHodge.Bridge.Disk
