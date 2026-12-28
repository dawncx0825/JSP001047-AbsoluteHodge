module
public import Bridge.SharpOriginal
public import Bridge.OrbitRealNeighborhood
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 520000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt Polynomial Puiseux
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

variable {i : ℤ} (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special i)

abbrev PencilModel.through := (Q₀).arrow.hom ≫ A.back

def tubeDomain : Set ((Q₀).main.X.pt ℂ) :=
  {x | ∃ v : N.U, v.val.val = A.through.pt x}

def inTube : ContinuousMap (tubeDomain A N) N.U where
  toFun z := z.property.choose
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (A.through.continuous_pt.comp continuous_subtype_val).congr fun z =>
      z.property.choose_spec.symm

theorem above_center (x : A.H.Pt) (hx : x = A.H.a) :
    (Sp.map A.F.ψ).pt (A.H.seat x) = (S₀).s := by
  change _ = W.seat (W.loc W.zero)
  rw [hx,W.loc_zero,← A.pt.anchored,Sp.map_pt]
  change Sp.pt ((Sp.pt A.H.a.toRingHom).toRingHom.comp A.F.ψ) = _
  rw [Sp.toRingHom_pt]
  rfl

local notation "Y₀" => ambient (M.baseChange A.F.ψ)
theorem center_near :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z : (family (Y₀)).X.pt ℂ,
      (family (Y₀)).π.pt z = Sp.pt (eval₂RingHom A.H.a.toRingHom t) →
      z.support ∈ A.sweep.I.support →
      ∃ v : N.U, v.val.val = (cylinderMap M A.F.ψ).pt ((projY (Y₀)).pt z) := by
  have liftOpen : ∃ U : Set ((ambient M).X.pt ℂ), IsOpen U ∧
      (Subtype.val : (S₀).total.pt (S₀).s → _) ⁻¹' U = N.U := (IsInducing.subtypeVal.isOpen_iff).mp N.op
  obtain ⟨U,op,e⟩ := liftOpen
  have := projective (M.baseChange A.F.ψ)
  have base (x : (Y₀).X.pt ℂ) (hx : (Y₀).π.pt x = Sp.pt A.H.a.toRingHom) :
      (ambient M).π.pt ((cylinderMap M A.F.ψ).pt x) = (S₀).s := by
    rw [(cylinder_square M A.F.ψ).pt_comm,hx]
    exact above_center A A.H.a rfl
  have small := near_projective (Y := Y₀) A.H.a.toRingHom A.sweep.I
    ((cylinderMap M A.F.ψ).pt ⁻¹' U) (op.preimage (cylinderMap M A.F.ψ).continuous_pt)
    (by
      intro x hx h
      let y : (S₀).total.pt (S₀).s := ⟨_,base x hx⟩
      have mem : y ∈ (S₀).special := by
        rw [Fiber.special_eq]
        change ((cylinderMap M A.F.ψ).pt x).support ∉ range (enter M).hom
        rw [support_pt,← A.support]
        exact h
      have hy := N.sub mem
      rw [← e] at hy
      exact hy)
  filter_upwards [small] with t ht z eq hz
  have bx : (Y₀).π.pt ((projY (Y₀)).pt z) = Sp.pt A.H.a.toRingHom := by
    rw [((Y₀).cart (Sp.map Polynomial.C)).pb.pt_comm,eq,Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext fun x => eval₂_C _ _)
  refine ⟨⟨⟨_,base _ bx⟩,?_⟩,rfl⟩
  rw [← e]
  exact ht z eq hz

#print axioms center_near
end AbsoluteHodge.Bridge.Affine.Pencil
