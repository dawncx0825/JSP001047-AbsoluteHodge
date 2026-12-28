module
public import Bridge.SeedCylinderRel
public import OAI.NumberTheory.Transcendence.Geo.Smooth.ProdOpen
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! A compactified cylinder and its two extra marked sections.
These assertions concern the geometry before choosing a pencil. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence Spread Spread.Tower IteratedPeriods
set_option maxHeartbeats 2200000
namespace Pencil
open ProjectiveLine SFT Set Disk.Layers
variable {R : Type} [CommRing R] (M : AffineCompactification R)

theorem projective : IsProjective (ambient M).π := by
  have := M.projective
  exact IsProjective.comp (ProjectiveLine.π M.bar.X) M.bar.π

theorem dimension (x : (ambient M).X) : (ambient M).π.rdim x = M.d+1 := by
  have := M.snc.smooth
  change (ProjectiveLine.π M.bar.X ≫ M.bar.π).rdim x = M.d+1
  rw [Scheme.Hom.rdim_comp,rdim_π,M.rdim_eq,Nat.add_comm]

theorem snc : (ambient M).π.SNC (boundary M) :=
  (snc_centerIdeal M.bar.X).comp M.snc

theorem affine (a : IsAffine M.U.X) : IsAffine (interior M).X :=
  prod_isAffine M.U (Gm R)

def compact : AffineCompactification R := by
  let := M.ft
  let e := Fintype.equivFin (M.Label ⊕ Fin 2)
  let : LinearOrder (M.Label ⊕ Fin 2) := LinearOrder.lift' e e.injective
  exact {
    bar := ambient M
    Label := M.Label ⊕ Fin 2
    D := boundary M
    snc := snc M
    projective := projective M
    U := interior M
    j := enter M
    range := boundary_range M
    d := M.d+1
    rdim_eq := dimension M
    hyperplane := chart_full M }

def withMarkers : (M.Label ⊕ Fin 2) ⊕ Unit → (ambient M).X.IdealSheafData :=
  Sum.elim (boundary M) (fun _ => doubleIdeal M.bar.X)

theorem marker_snc (u : Sp R ⟶ Sp ℚ) :
    (ambient M).π.SNC (withMarkers M) := by
  let e := Equiv.sumAssoc M.Label (Fin 2) Unit
  have h := ((line_snc M.bar.X (M.bar.π ≫ u)).comp M.snc).restrict e.injective
  have eq : withMarkers M =
      Sum.elim (fun i => (M.D i).comap (ProjectiveLine.π M.bar.X))
        (Sum.elim (centerIdeal M.bar.X) (fun _ : Unit => doubleIdeal M.bar.X)) ∘ e := by
    funext i
    rcases i with (i|i)|i <;> rfl
  rw [eq]
  exact h

#print axioms compact
#print axioms affine
#print axioms marker_snc
end Pencil
end AbsoluteHodge.Bridge.Affine
