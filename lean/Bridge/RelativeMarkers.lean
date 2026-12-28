module
public import Bridge.RelativeOpenPass

/-! A change of coefficients preserves all the boundary ideals,
including the two extra markers on the projective line. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000
open ProjectiveLine Disk.Layers

theorem marker_pullback {S T : Scheme.{0}} (f : S ⟶ T)
    (s : S ⟶ ProjectiveLine S) (t : T ⟶ ProjectiveLine T)
    (a : s ≫ ProjectiveLine.π S = 𝟙 _) (b : t ≫ ProjectiveLine.π T = 𝟙 _)
    (h : s ≫ ProjectiveLine.map f = f ≫ t) :
    IsPullback s f (ProjectiveLine.map f) t := by
  refine .of_right ?_ h (isPullback_map f).flip
  rw [a,b]
  exact .of_horiz_isIso ⟨by rw [Category.id_comp,Category.comp_id]⟩

theorem double_comap {S T : Scheme.{0}} (f : S ⟶ T) :
    (doubleIdeal T).comap (ProjectiveLine.map f) = doubleIdeal S := by
  have a := marker_pullback f (oneS S) (oneS T) (mk_π ..) (mk_π ..)
    (by simp [oneS,mk_map,comp_mk])
  have b := marker_pullback f (twoS S) (twoS T) (mk_π ..) (mk_π ..)
    (by simp [twoS,mk_map,comp_mk])
  rw [doubleIdeal,doubleIdeal,comap_mul,Spread.Tower.ker_comap a.flip,
    Spread.Tower.ker_comap b.flip]

variable {R B : Type} [CommRing R] [CommRing B] (M : AffineCompactification R)
    (φ : R →+* B)

abbrev cylinderMap := ProjectiveLine.map (M.bar.cart (Sp.map φ)).hom

theorem cylinder_square :
    IsPullback (cylinderMap M φ) (ambient (M.baseChange φ)).π (ambient M).π (Sp.map φ) :=
  (isPullback_map (M.bar.cart (Sp.map φ)).hom).paste_vert (M.bar.cart (Sp.map φ)).pb

theorem boundary_comap (i : M.Label ⊕ Fin 2) :
    (boundary M i).comap (cylinderMap M φ) = boundary (M.baseChange φ) i := by
  cases i with
  | inl j =>
    let c := (M.bar.cart (Sp.map φ)).hom
    change ((M.D j).comap (ProjectiveLine.π M.bar.X)).comap (ProjectiveLine.map c) =
      ((M.D j).comap c).comap (ProjectiveLine.π _)
    rw [← comap_comp,map_π,comap_comp]
  | inr j => exact comap_map_centerIdeal _ _

theorem marked_comap (i : (M.Label ⊕ Fin 2) ⊕ Unit) :
    (withMarkers M i).comap (cylinderMap M φ) = withMarkers (M.baseChange φ) i := by
  cases i with
  | inl j => exact boundary_comap M φ j
  | inr j => exact double_comap _

theorem in_cylinder (x : (ambient (M.baseChange φ)).X) :
    cylinderMap M φ x ∈ range (enter M).hom ↔ x ∈ range (enter (M.baseChange φ)).hom := by
  rw [boundary_range,boundary_range]
  apply forall_congr'
  intro i
  rw [← boundary_comap M φ i,support_comap]
  rfl

#print axioms cylinder_square
#print axioms marked_comap
#print axioms in_cylinder
end AbsoluteHodge.Bridge.Affine.Pencil
