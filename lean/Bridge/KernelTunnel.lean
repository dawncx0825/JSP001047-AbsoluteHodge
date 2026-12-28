module
public import Bridge.KernelRead
public import Bridge.SharpBetti
/-! The central marked fiber maps into the time-zero hypersurface;
the tube map restricts to its usual inclusion. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 1100000
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix Topology Scheme.pt Polynomial Puiseux

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "s₀" => A.H.a.toRingHom
local notation "I₀" => A.sweep.I
abbrev placeIn (z : ℂ) := level (s₀) (Y₀) (I₀) z
abbrev placeOver (U : Set ℂ) := area (s₀) (Y₀) (I₀) U
abbrev send := projY (Y₀) ≫ cylinderMap M A.F.ψ

theorem start :
    ∃ k : C((S₀).special,placeIn A 0), ∀ y, (send A).pt (k y).val = y.val.val := by
  let e := (cylinder_square M A.F.ψ).anHomeomorph (above_center A A.H.a rfl)
  let j : (S₀).special → (Y₀).pt (Sp.pt (s₀)) := fun y => e.symm y.val
  have cont : Continuous j := e.symm.continuous.comp continuous_subtype_val
  have eq (y : (S₀).special) : (cylinderMap M A.F.ψ).pt (j y).val = y.val.val :=
    congrArg Subtype.val (e.apply_symm_apply y.val)
  let l (y : (S₀).special) := (sectionAt (Y₀) 0).pt (j y).val
  have mem (y : (S₀).special) : l y ∈ placeIn A 0 := by
    constructor
    · have hm : y.val.val.support ∉ range (enter M).hom := by
        exact (show ∀ w ∈ (S₀).special, w.val.support ∉ range (enter M).hom from by
          rw [Fiber.special_eq];intro w hw;exact hw) y.val y.property
      rw [← eq y,support_pt,← A.support,← mem_support_iff_stalk_ne_top,support_comap] at hm
      change ((sectionAt (Y₀) 0).pt (j y).val).support ∈ _
      rw [support_pt]
      exact hm
    · have es : sectionAt (Y₀) 0 ≫ (family (Y₀)).π = (Y₀).π ≫ Sp.map (evalRingHom 0) :=
        ((Y₀).cart (Sp.map (Polynomial.C : A.H.A →+* A.H.A[X]))).pb.lift_snd ..
      unfold l
      rw [← pt_comp,es,pt_comp,(j y).property,Sp.map_pt,Sp.toRingHom_pt,atTime]
      congr 1
      apply Polynomial.ringHom_ext
      · intro x; simp
      · simp
  refine ⟨⟨fun y => ⟨_,mem y⟩,((sectionAt (Y₀) 0).continuous_pt.comp
    (continuous_subtype_val.comp cont)).subtype_mk _⟩,fun y => ?_⟩
  change (send A).pt ((sectionAt (Y₀) 0).pt _) = _
  rw [send,← pt_comp,← Category.assoc,section_proj,Category.id_comp,eq]

variable (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)

theorem tunnel :
    ∃ U ∈ 𝓝 (0:ℂ), ∃ v : C(placeOver A U,N.U), ∀ x, (v x).val.val = (send A).pt x.val := by
  let U := {t | ∀ z : (family (Y₀)).X.pt ℂ, (family (Y₀)).π.pt z = atTime (s₀) t →
    z.support ∈ (I₀).support → ∃ v : N.U, v.val.val = (send A).pt z}
  have mem : U ∈ 𝓝 (0:ℂ) := center_near A N
  have h (x : placeOver A U) : ∃ v : N.U, v.val.val = (send A).pt x.val := by
    obtain ⟨hz,t,ht,eq⟩ := x.property
    exact ht _ eq hz
  choose v hv using h
  refine ⟨U,mem,⟨v,?_⟩,hv⟩
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact ((send A).continuous_pt.comp continuous_subtype_val).congr fun x => (hv x).symm

#print axioms start
#print axioms tunnel
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
