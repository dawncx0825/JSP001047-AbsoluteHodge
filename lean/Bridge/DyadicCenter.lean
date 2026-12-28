module
public import Bridge.DyadicPencil
public import Bridge.SharpBetti

/-! The central realization uses the literal closed subscheme of the
polynomial family and the canonical leg at the specified complex point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 1600000
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Groups Matrix RankTest.Tate Betti Disk Disk.Shore Cell
open Topology Scheme.pt Polynomial
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "F₀" => total A.sweep.I
local notation "c₀" => Sp.pt (A.Q.axis 0)
local notation "idC" => Sp.pt (RingHom.id ℂ)

namespace PencilModel
abbrev outer := incl A.sweep.I ≫ projY (Y₀) ≫ cylinderMap M A.F.ψ

theorem outer_at (z : (F₀).X.pt ℂ)
    (e : (Sp.map C).pt ((F₀).π.pt z) = A.H.seat A.H.a) :
    (S₀).total.π.pt (A.outer.pt z) = (S₀).s := by
  have hz : (family (Y₀)).π.pt ((incl A.sweep.I).pt z) = (F₀).π.pt z := by
    rw [← pt_comp,show incl A.sweep.I ≫ (family (Y₀)).π = (F₀).π from
      ((family (Y₀)).closedImm A.sweep.I).over]
  change (ambient M).π.pt _ = _
  rw [outer,pt_comp (incl A.sweep.I) _ z,pt_comp (projY (Y₀)) (cylinderMap M A.F.ψ) _,
    (cylinder_square M A.F.ψ).pt_comm,
    ((Y₀).cart (Sp.map Polynomial.C)).pb.pt_comm,hz,e]
  exact above_center A A.H.a rfl

theorem axis_fixed (t : ℂ) :
    (Sp.map C).pt (Sp.pt (A.Q.axis t)) = A.H.seat A.H.a := by
  rw [Sp.map_pt,Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext fun x => eval₂_C _ _)

theorem central_mem (z : (F₀).pt c₀) :
    (⟨A.outer.pt z.val,A.outer_at z.val (by rw [z.property];exact A.axis_fixed 0)⟩ :
      (S₀).total.pt (S₀).s) ∈ (S₀).special := by
  let y := (incl A.sweep.I).pt z.val
  have hy : (family (Y₀)).π.pt y = Sp.pt (eval₂RingHom A.H.a.toRingHom 0) := by
    change (family (Y₀)).π.pt ((incl A.sweep.I).pt z.val) = _
    rw [← pt_comp,show incl A.sweep.I ≫ (family (Y₀)).π = (F₀).π from
      ((family (Y₀)).closedImm A.sweep.I).over,z.property,Ramified.axis,zero_pow A.Q.nz]
  have hx : (Y₀).π.pt ((projY (Y₀)).pt y) = Sp.pt A.H.a.toRingHom := by
    rw [((Y₀).cart (Sp.map Polynomial.C)).pb.pt_comm,hy,Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext fun x => eval₂_C _ _)
  have same : (sectionAt (Y₀) 0).pt ((projY (Y₀)).pt y) = y := by
    apply ((Y₀).cart (Sp.map Polynomial.C)).pb.pt_ext
    · rw [← pt_comp,section_proj,pt_id]
    · have h : sectionAt (Y₀) 0 ≫ (family (Y₀)).π = (Y₀).π ≫ Sp.map (evalRingHom 0) :=
        ((Y₀).cart (Sp.map (C : A.H.A →+* A.H.A[X]))).pb.lift_snd ..
      rw [← pt_comp,h,pt_comp,hx,hy,Sp.map_pt,Sp.toRingHom_pt]
      congr 1
      apply Polynomial.ringHom_ext <;> simp
  rw [Fiber.special_eq]
  change (A.outer.pt z.val).support ∉ range (enter M).hom
  rw [outer,pt_comp,pt_comp,support_pt,← A.support,← mem_support_iff_stalk_ne_top,
    support_comap]
  change sectionAt (Y₀) 0 ((projY (Y₀)).pt y).support ∈ A.sweep.I.support
  rw [← support_pt,same]
  change y.support ∈ (A.sweep.I.support : Set _)
  rw [← (family (Y₀)).ker_closedImm A.sweep.I,support_ker]
  apply subset_closure
  unfold y
  rw [support_pt]
  exact mem_range_self ..

def toSpecial : C((F₀).pt c₀, (S₀).special) :=
  ⟨fun z => ⟨_,A.central_mem z⟩,
    ((A.outer.continuous_pt.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

def centralHB (R : Type) [Ring R] (i : ℤ) :
    cohom R (S₀).special i →ₗ[R] (Q₀).closedFiber.HB idC R i :=
  ((single (F₀)).bc (Sp.map (A.Q.axis 0))).pullB R i (pt_idC c₀) ∘ₗ
    (singleB c₀ R i (F₀)).symm.toLinearMap ∘ₗ pullH R A.toSpecial i

def centralET (i : ℤ) :
    cohom ℚ (S₀).special i →ₗ[ℚ] (Q₀).closedFiber.ET 2 i :=
  (Q₀).closedFiber.BET idC 2 i ∘ₗ A.centralHB ℚ i

#print axioms centralET
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
