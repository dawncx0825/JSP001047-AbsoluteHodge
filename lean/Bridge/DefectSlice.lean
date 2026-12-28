module
public import Bridge.HodgePropagateSlice
public import Bridge.CurveInvariantCompact

/-! A vector in a fixed Betti marking suffices as the Hodge defect.
We use the canonical projection along the Hodge filtration. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing
open scoped BSD.Common.Analytic

theorem projection_natural {E E' : Type} [AddCommGroup E] [AddCommGroup E']
    [Module ℂ E] [Module ℂ E'] {P Q : Submodule ℂ E} {P' Q' : Submodule ℂ E'}
    (h : IsCompl P Q) (h' : IsCompl P' Q')
    (u : E →+ E') (hu : ∀ x ∈ P, u x ∈ P') (hv : ∀ x ∈ Q, u x ∈ Q') (v : E) :
    u (P.projection Q h v) = P'.projection Q' h' (u v) := by
  let a := P.projection Q h v
  let b := Q.projection P h.symm v
  have ea : P'.projection Q' h' (u a) = u a :=
    Submodule.projection_apply_left h' ⟨_,hu a (Submodule.projection_apply_mem h v)⟩
  have eb : P'.projection Q' h' (u b) = 0 :=
    Submodule.projection_apply_right h' ⟨_,hv b (Submodule.projection_apply_mem h.symm v)⟩
  have e : a + b = v := DFunLike.congr_fun (Submodule.projection_add_projection_eq_id h) v
  change u a = _
  nth_rw 1 [← e]
  rw [map_add,map_add,ea,eb,add_zero]

variable {R : Type} [CommRing R] {X Y : QP R}

def defect (hX : X.Proj) (r : R →+* ℂ) (n p : ℤ) :
    (X.B r ℂ).slice n →ₗ[ℂ] (X.B r ℂ).slice n :=
  Submodule.projection _ _ (opposed X r n p hX).symm

theorem defect_zero_iff (hX : X.Proj) (r : R →+* ℂ) (n p : ℤ)
    (v : (X.B r ℂ).slice n) :
    defect hX r n p v = 0 ↔ v.val ∈ (X.MH r).F p :=
  Submodule.projection_apply_eq_zero_iff (opposed X r n p hX).symm

theorem defect_natural (hX : X.Proj) (hY : Y.Proj) (f : X ⟶ Y) (r : R →+* ℂ)
    (n p : ℤ) (v : (Y.B r ℂ).slice n) :
    (f.B r ℂ).slice n (defect hY r n p v) = defect hX r n p ((f.B r ℂ).slice n v) :=
  projection_natural (opposed Y r n p hY).symm (opposed X r n p hX).symm
    ((f.B r ℂ).slice n) (fun _ hx => (QP.MH_pull f r).g _ hx)
    (fun _ hx => (QP.MH_pull f r).f _ hx) v

end AbsoluteHodge.Bridge.Disk
