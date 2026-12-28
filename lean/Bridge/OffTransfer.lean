module
public import Bridge.LefEmbedding
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! The local equation on the coefficient extension is transported to
the original complex fiber using the Cartesian homeomorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Scheme.pt Polynomial
set_option maxHeartbeats 1800000
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x
local notation "Y₀" => ambient (M.baseChange A.F.ψ)

abbrev seatSpace := (Y₀).pt (Sp.pt (A.seatAlong x).toRingHom)

def seatBack : A.seatSpace x ≃ₜ (F₀).total.pt (F₀).s :=
  (cylinder_square M A.F.ψ).anHomeomorph (A.seatAlong_base x)

theorem seatBack_val (y : A.seatSpace x) :
    (A.seatBack x y).val = (cylinderMap M A.F.ψ).pt y.val := rfl

theorem seatBack_special (y : A.seatSpace x) (v : (Y₀).X.Rawˣ)
    (z : y.val.eval (v.val * A.j.w) = 0) : A.seatBack x y ∈ (F₀).special := by
  obtain ⟨u,e,hu⟩ := A.j.power
  have n : ¬ IsUnit (A.j.w y.val.support) := by
    intro unit
    rw [map_mul] at z
    exact mul_ne_zero ((v.isUnit.map y.val.eval).ne_zero) ((eval_ne_zero_iff ..).mpr unit) z
  rw [Fiber.special_eq]
  change (A.seatBack x y).val.support ∉ range (enter M).hom
  rw [seatBack_val,support_pt,in_cylinder]
  intro inside
  apply n
  rw [e,Pi.pow_apply]
  exact ((hu _).mpr inside).pow _

theorem frame_function (y : A.seatSpace x) (v : (Y₀).X.Rawˣ)
    (reg : (Y₀).X.RegAt y.val.support (v.val * A.j.w)) :
    ∃ f : (F₀).total.pt (F₀).s → ℂ,
      HolAt f (A.seatBack x y) ∧ (∀ w, f w = 0 → w ∈ (F₀).special) ∧
      ∀ p : A.seatSpace x, f (A.seatBack x p) = p.val.eval (v.val * A.j.w) := by
  let g : A.seatSpace x → ℂ := fun p => p.val.eval (v.val * A.j.w)
  let E := A.seatBack x
  have hg : HolAt g y := (reg.holAt_eval).comp regAt_subtype_val
  have hi : HolAt E.symm (E y) :=
    (cylinder_square M A.F.ψ).regAt_anHomeomorph_symm (A.seatAlong_base x) _
  have hg' : HolAt g (E.symm (E y)) := by rw [E.symm_apply_apply]; exact hg
  refine ⟨g ∘ E.symm,hg'.comp hi,?_,?_⟩
  · intro w h
    have p := A.seatBack_special x (E.symm w) v h
    change E (E.symm w) ∈ _ at p
    rwa [E.apply_symm_apply] at p
  · intro p
    change g (E.symm (E p)) = g p
    rw [E.symm_apply_apply]

#print axioms frame_function
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
