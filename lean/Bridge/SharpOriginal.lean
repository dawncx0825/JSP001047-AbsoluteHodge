module
public import Bridge.SharpProper
public import Bridge.SharpSector
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt Polynomial Puiseux
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

abbrev PencilModel.back := (Q₀).toAmbient ≫ cylinderMap M A.F.ψ
abbrev PencilModel.base := Sp.map (Q₀).baseMap ≫ Sp.map A.F.ψ

theorem PencilModel.cart : IsPullback A.back (Q₀).host.π (ambient M).π A.base := by
  exact (Q₀).cart.paste_horiz (cylinder_square M A.F.ψ)

theorem PencilModel.center {x : (C₀).W.Pt} (hx : (C₀).baseHom.pt x = (H₀).a) :
    A.base.pt ((C₀).W.seat x) = (S₀).s := by
  change _ = W.seat (W.loc W.zero)
  rw [PencilModel.base,pt_comp,(Q₀).base_read x hx,W.loc_zero,← A.pt.anchored]
  rw [Sp.map_pt]
  change Sp.pt ((Sp.pt A.H.a.toRingHom).toRingHom.comp A.F.ψ) = _
  rw [Sp.toRingHom_pt]
  rfl

def PencilModel.original {x : (C₀).W.Pt} (hx : (C₀).baseHom.pt x = (H₀).a) :
    (Q₀).host.pt ((C₀).W.seat x) ≃ₜ (S₀).total.pt (S₀).s :=
  A.cart.anHomeomorph (A.center hx)

#print axioms PencilModel.cart
#print axioms PencilModel.center
end AbsoluteHodge.Bridge.Affine.Pencil
