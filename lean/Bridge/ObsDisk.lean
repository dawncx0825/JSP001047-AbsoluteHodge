module
public import Bridge.ObsCurve

/-! Filtering in an initial frame along a continuously chosen path branch. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence MumfordTate.Spec Curves
open AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic

variable {R A : Type} [CommRing R] [TopologicalSpace A] {Y : QP R} (h : Y.Proj)
    (s : C(A, R →+* ℂ)) {a : A} (n : ℤ)
    {ι : Type} [Fintype ι] (e : (Y.B (s a) ℂ).slice n ≃ₗ[ℂ] (ι → ℂ))
    {D : Set ℂ} (b : D → A) (hb : Continuous b) (β : ∀ x : D, πpath a (b x))
    (path : ∀ x y (q : πpath x y), β y = (β x).trans (q.push hb))
local notation "τ" => lineParam s b hb

def diskFrame (t : D) : Y.B ((τ) t) ℂ →ₗ[ℂ] (ι → ℂ) :=
  (back h s n e (β t)).toLinearMap.comp (grade Y (s (b t)) n)

theorem diskFrame_eq (p j : ℤ) (t : D) (v : ι → ℂ) :
    v ∈ flags h s n e p (b t) (β t) j ↔
      v ∈ diskFrame h s n e b hb β t '' ((Y.scene ((τ) t)).step (p+j)) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.val,(step_iff _ _ _ h _).mpr hx,?_⟩
    exact congrArg (back h s n e (β t)) (Subtype.ext ((DG.mem_slice.mp x.property).eq))
  · rintro ⟨x,hx,rfl⟩
    exact ⟨grade Y ((τ) t) n x,grade_cut Y _ _ _ h x hx,rfl⟩

include path in
theorem diskFrame_parallel (x y : D) (q : Path x y) (u) :
    diskFrame h s n e b hb β y (Y.motion (τ) ℂ q u) = diskFrame h s n e b hb β x u := by
  let δ : πpath (b x) (b y) := (PathQ.mk q).push hb
  have eq : grade Y ((τ) y) n (Y.motion (τ) ℂ q u) =
      move h s n δ (grade Y ((τ) x) n u) := Subtype.ext (DG.Hom.part_apply₀ _ _ _)
  have step (v : (Y.B (s (b x)) ℂ).slice n) :
      back h s n e (β y) (move h s n δ v) = back h s n e (β x) v := by
    change e ((move h s n (β y)).symm (move h s n δ v)) = e ((move h s n (β x)).symm v)
    apply congrArg e
    apply (move h s n (β y)).injective
    rw [LinearEquiv.apply_symm_apply,path x y (.mk q),move_trans,LinearEquiv.apply_symm_apply]
  exact (congrArg (back h s n e (β y)) eq).trans (step _)

include path in
theorem disk_varies (p : ℤ) {B : Matrix ι ι ℂ}
    (hB : ∀ x γ, P6.PoGeo.PurePol B (flags h s n e p x γ))
    (hv : Horizontal Y (lineParam s b hb)) :
    P6.PoGeo.Varies (fun w : D => w.val) B (fun w => flags h s n e p (b w) (β w)) := by
  refine ⟨continuous_subtype_val,fun w => hB _ _,?_⟩
  intro w j v hw
  obtain ⟨f,hf,an,m,d⟩ := hv _ (diskFrame_parallel h s n e b hb β path) w (p+j) v
    ((diskFrame_eq h s n e b hb β p j w v).mp hw)
  refine ⟨f,hf,an,m.mono fun t ht => (diskFrame_eq h s n e b hb β p j t _).mpr ht,?_⟩
  rw [diskFrame_eq h s n e b hb β p (j-1),show p+(j-1) = p+j-1 by omega]
  exact d

end AbsoluteHodge.Bridge.ObsGeom
