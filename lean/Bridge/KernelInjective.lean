module
public import Bridge.KernelTarget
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
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

open Disk.Layers.Front
variable (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)
    {x : A.Q.C.W.Mark} (hx : portion A.Q.main (tubeDomain A N) (A.Q.C.W.loc x))

theorem inj_at (base : (C₀).baseHom.pt ((C₀).W.loc x) = (H₀).a)
    {t : ℂ} (ht : (((C₀).W.loc x) (C₀).w)^(Q₀).r = t)
    {U : Set ℂ} (h : t ∈ U) (h₀ : (0:ℂ) ∈ U)
    (v : C(placeOver A U,N.U)) (hv : ∀ y, (v y).val.val = (send A).pt y.val)
    (zero : ∀ c : cohom ℚ (placeOver A U) M.d,
       pullH ℚ (stage (s₀) (Y₀) (I₀) h) M.d c = 0 →
       pullH ℚ (stage (s₀) (Y₀) (I₀) h₀) M.d c = 0) :
    Function.Injective (specializeAt A N (x := x) hx) := by
  obtain ⟨k,hk⟩ := endLift A base ht
  obtain ⟨l,hl⟩ := start A
  have comm : v.comp (stage (s₀) (Y₀) (I₀) h) =
      ((inTube A N).comp (toPortion hx)).comp k := by
    refine ContinuousMap.ext fun y => Subtype.ext (Subtype.ext ?_)
    exact (hv (stage (s₀) (Y₀) (I₀) h y)).trans ((hk y).trans (toPortion hx (k y)).property.choose_spec.symm)
  have origin : (v.comp (stage (s₀) (Y₀) (I₀) h₀)).comp l = subIncl N.sub := by
    refine ContinuousMap.ext fun y => Subtype.ext (Subtype.ext ?_)
    exact (hv (stage (s₀) (Y₀) (I₀) h₀ (l y))).trans (hl y)
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hz : pullH ℚ ((inTube A N).comp (toPortion hx)) M.d (N.map y) = 0 := by
    have hy₁ := congrArg (unitCopy (Fin (Q₀).rank)).symm hy
    simp only [specializeAt,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,map_zero] at hy₁
    have hy₂ := congrArg (readFiber (Q₀).m x) hy₁
    rwa [LinearEquiv.apply_symm_apply,map_zero,← pullH_comp_apply] at hy₂
  have hzero := zero (pullH ℚ v M.d (N.map y)) (by
    rw [← pullH_comp_apply,comm,pullH_comp_apply,hz,map_zero])
  have eq := congrArg (pullH ℚ l M.d) hzero
  rw [← pullH_comp_apply ℚ v,← pullH_comp_apply,origin,N.back,map_zero] at eq
  exact eq

#print axioms inj_at
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
