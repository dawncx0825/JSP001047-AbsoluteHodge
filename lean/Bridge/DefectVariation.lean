module
public import Bridge.DefectHorizontalChart

/-! The marked frame on the base is parallel on the parametrized disk.
The recentered Hodge filtration in it is a horizontal polarized variation. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1200000
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped Common.Analytic

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {D : Set ℂ}
    {a : D → W.Mark} (ha : Continuous a) (p : ℤ) {ι : Type} [Fintype ι]
    (e : fiber Y (2*p) W.zero ≃ₗ[ℂ] (ι → ℂ))
local notation "σ" => diskParam a ha

def diskCoord (w : D) : Y.B ((σ) w) ℂ →ₗ[ℂ] (ι → ℂ) :=
  (markedFrame hY e (a w)).toLinearMap.comp (grade Y ((σ) w) (2*p))

theorem diskCoord_eq (w : D) (j : ℤ) (v : ι → ℂ) :
    v ∈ markedF hY e j (a w) ↔
      v ∈ diskCoord hY ha p e w '' ((Y.scene ((σ) w)).step j) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.val,(step_iff _ _ _ hY _).mpr hx,?_⟩
    exact congrArg (markedFrame hY e (a w)) (Subtype.ext ((DG.mem_slice.mp x.property).eq))
  · rintro ⟨x,hx,rfl⟩
    exact ⟨grade Y ((σ) w) (2*p) x,grade_cut Y _ _ _ hY x hx,rfl⟩

theorem diskCoord_parallel (x y : D) (q : Path x y) (u) :
    diskCoord hY ha p e y (Y.motion (σ) ℂ q u) = diskCoord hY ha p e x u := by
  let γ : PathQ (a x) (a y) := (PathQ.mk q).push ha
  have eq : grade Y ((σ) y) (2*p) (Y.motion (σ) ℂ q u) =
      ride hY (γ.push (markEval W).continuous) (grade Y ((σ) x) (2*p) u) :=
    Subtype.ext (DG.Hom.part_apply₀ _ _ _)
  change e (carry hY (a y) W.zero (grade _ _ _ _)) = e (carry hY (a x) W.zero _)
  refine (congrArg (fun v => e (carry hY (a y) W.zero v)) eq).trans ?_
  have eq' (v : fiber Y (2*p) (a x)) :
      ride hY (γ.push (markEval W).continuous) v = carry hY (a x) (a y) v := by
    unfold carry
    rw [Subsingleton.elim γ (PathQ.some (a x) (a y))]
  let v := grade Y ((σ) x) (2*p) u
  exact congrArg e ((congrArg (carry hY (a y) W.zero) (eq' v)).trans
    (carry_trans hY _ _ _ v))

theorem marked_varies {B : Matrix ι ι ℂ}
    (hB : ∀ t, P6.PoGeo.PurePol B (fun j => markedF hY e (p+j) t))
    (hv : Horizontal Y (diskParam a ha)) :
    P6.PoGeo.Varies (fun w : D => w.val) B (fun w j => markedF hY e (p+j) (a w)) := by
  refine ⟨continuous_subtype_val,fun w => hB (a w),?_⟩
  intro w j v h
  obtain ⟨f,hf,an,m,d⟩ := hv _ (diskCoord_parallel hY ha p e) w (p+j) v
    ((diskCoord_eq hY ha p e w _ v).mp h)
  refine ⟨f,hf,an,m.mono fun t ht => (diskCoord_eq hY ha p e t _ _).mpr ht,?_⟩
  rw [show p+(j-1) = p+j-1 by omega]
  exact (diskCoord_eq hY ha p e w _ _).mpr d

end AbsoluteHodge.Bridge.Disk
