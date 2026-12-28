module
public import Bridge.SharpFixed
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt Polynomial Puiseux
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

variable (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "T₀" => A.Q.T
local notation "U₀" => Fin A.Q.rank × Unit
local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
open Disk.Layers.Front

variable {x : A.Q.C.W.Mark} (hx : portion A.Q.main (tubeDomain A N) (A.Q.C.W.loc x))
    (base : A.Q.C.baseHom.pt (A.Q.C.W.loc x) = A.Q.H.a)

def origin : ContinuousMap ((Q₀).host.pt ((C₀).W.seat ((C₀).W.loc x))) ((S₀).total.pt (S₀).s) :=
  ⟨A.original base,(A.original base).continuous⟩

theorem origin_square :
    (subVal N.U).comp ((inTube A N).comp (toPortion hx)) =
      (origin A (x := x) base).comp ((Q₀).arrow.an ((C₀).W.seat ((C₀).W.loc x))) := by
  ext y : 1
  exact Subtype.ext ((toPortion hx y).property.choose_spec)

include base in
theorem specialize_ambient (v : U₀ → ℚ)
    (hv : Restricted (Q₀).arrow (Q₀).m (C₀).W.zero v) :
    ∃ w, specializeAt A N (x := x) hx (pullH ℚ (subVal (S₀).special) M.d w) = v := by
  obtain ⟨u,hu⟩ := (A.B.ker x v).mp ((A.B.ker _ v).mpr hv)
  let s := (C₀).W.seat ((C₀).W.loc x)
  have home : IsHomeomorph (origin A (x := x) base) := (A.original base).isHomeomorph
  obtain ⟨w,hw⟩ := (pullH_bijective ℚ _ home M.d).surjective (singleB s ℚ M.d (Q₀).host u)
  refine ⟨w,?_⟩
  apply (unitCopy (Fin (Q₀).rank)).symm.injective
  simp only [specializeAt,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,N.amb]
  apply (readFiber (Q₀).m x).injective
  rw [LinearEquiv.apply_symm_apply,← pullH_comp_apply,← pullH_comp_apply,origin_square A N (x := x) hx base,
    pullH_comp_apply,hw,← singleB_pullB]
  exact congrArg (singleB s ℚ M.d (Q₀).main) hu

#print axioms origin_square
#print axioms specialize_ambient
end AbsoluteHodge.Bridge.Affine.Pencil
