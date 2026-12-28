module
public import Bridge.SharpDetector
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Groups Matrix RankTest.Tate Betti Disk Disk.Shore
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (b : Marking W I (Cell.single M.U) i) (e : i = (M.d : ℤ))
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
local notation "U₀" => Fin A.Q.rank × Unit

local notation "D₀" => A.Q.H
local notation "T₀" => A.Q.T
local notation "C₀" => A.Q.C


theorem geometric_cycles (ir : IrredAtHome A.Q.C A.B.V.toArithmeticSystem)
    {Z : SchFT A.Q.H.A} [sm : Smooth Z.π] [pr : IsProjective Z.π]
    [co : ConnectedSpace (Z.pt (A.Q.H.seat (A.Q.H.loc A.Q.H.zero)))]
    (dim : ∀ p, Z.π.rdim p = a) (j k : Z ⟶ A.Q.member)
    (hom : ((A.Q.arrow.an _).comp (endpointMap j)).Homotopic
      ((A.Q.arrow.an _).comp (endpointMap k)))
    (diff : pullH ℚ (endpointMap j) M.d ≠ pullH ℚ (endpointMap k) M.d) : RelatedCycles A :=
  ⟨ir,Z,sm,pr,co,j,k,dim,equal_ambient j k hom,detect_difference j k diff⟩

variable (X : HodgeSystem 2 W (I × Unit))

structure Remaining (sp : Before (i := i) A) (z : ℂ) : Prop where
  zero : LinearMap.ker sp ≤ LinearMap.range (pullH ℚ (subVal (S₀).special) i)
  ar : ∀ (σ : ℂ ≃+* ℂ) (k : ∀ t, σ ((D₀).loc (D₀).zero t) = (D₀).loc (D₀).zero t)
      (r : (C₀).W.Route ((C₀).W.loc ((T₀).atZ (D₀).zero z)) ((C₀).W.loc ((T₀).atZ (D₀).zero z))),
      Transports ((C₀).setting (D₀).zero z) ((C₀).setting (D₀).zero z) σ.toRingHom r →
      (A.B.V.tr ((T₀).atZ (D₀).zero z) ((T₀).atZ (D₀).zero z) r).val *
        (specialized M b e (projectSpecial A sp)).map (algebraMap ℚ ℚ_[2]) =
        (specialized M b e (projectSpecial A sp)).map (algebraMap ℚ ℚ_[2]) *
        ((X.pull A.route).dual.tr (D₀).zero (D₀).zero ((D₀).via σ.toRingHom k)).val
  limit : LimitChecks (X.pull A.route) (T₀) A.B.V (specialized M b e (projectSpecial A sp))


theorem at_boundary_near (gen : DualSupply A.Q.C A.B.V) {sp : Before (i := i) A} {z : ℂ}
    (near : NearSpecial A sp z) (h : Remaining b e A X sp z) : AtBoundary M b e X :=
  ⟨A.Q.H,A.route,A.Q.C,A.Q.T,FI.of (Fin A.B.rank),A.B.V,z,projectSpecial A sp,
    A.pointed,A.Q.faithful,near.kernel A h.zero,
    A.Q.one,A.Q.large,A.B.pol,A.B.nil,gen,near.good,special_fixed b e A sp near.fixed,
    h.ar,h.limit.1,h.limit.2⟩

def NearCriterion : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) (2*(a:ℤ))) (R : HodgeSystem 2 H (Fin n)),
    0 < a → ∀ e : 2*(a:ℤ) = (M.d : ℤ), IsAffine M.U.X →
    (∀ s, Nonempty (M.U.pt (H.seat (H.loc s)))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    ∃ (A : PencilModel H M a) (sp : Before (i := 2*(a:ℤ)) A) (z : ℂ),
      (RelatedCycles A ∨ JointRestrictions A) ∧ NearSpecial A sp z ∧ Remaining b e A (RankTest.middleTwist R a) sp z

theorem boundary_of_near_criterion (h : NearCriterion) : BoundaryRealization := by
  intro H inj M a n ne b R pos e af pt l rail i t
  obtain ⟨A,sp,z,cycles,near,cmp⟩ := h H inj M a n b R pos e af pt l rail i t
  exact at_boundary_near b e A _ (cycles.elim (supply_of_cycles A e) JointRestrictions.supply) near cmp

theorem absolute_of_near_criterion (h : NearCriterion) : JSP001047 :=
  absolute_of_boundary (boundary_of_near_criterion h)



#print axioms geometric_cycles
#print axioms at_boundary_near
#print axioms boundary_of_near_criterion
#print axioms absolute_of_near_criterion
end AbsoluteHodge.Bridge.Affine.Pencil
