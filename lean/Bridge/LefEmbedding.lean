module
public import Bridge.LefAlong
public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison

/-! The point map used to transport cohomology is the holomorphic closed
embedding of the moving smooth hypersurface in the fixed ambient fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Scheme.pt Polynomial
set_option maxHeartbeats 1500000

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark) {z : ℂ} (h : A.Q.C.Good x z)
local notation "F₀" => A.alongFiber x
local notation "Q₀" => A.Q
local notation "T₀" => A.Q.T
local notation "C₀" => A.Q.C

include h in
theorem over_fixed :
    A.base.pt ((C₀).W.seat (A.pinOver x z)) = (F₀).s := by
  rw [base,pt_comp,Sp.map_pt (Q₀).baseMap]
  change (Sp.map A.F.ψ).pt (Sp.pt
    ((Sp.pt (A.pinOver x z).toRingHom).toRingHom.comp (Q₀).baseMap)) = _
  rw [Sp.toRingHom_pt,Ramified.baseMap,← RingHom.comp_assoc,
    (Q₀).clock_moving x _ ((T₀).base _ _ h),← A.seatAlong_base x]
  exact congrArg (Sp.map A.F.ψ).pt (congrArg Sp.pt (RingHom.ext fun t => eval₂_C _ _))

theorem fixedEmbedding : HolEmbedding (A.fixedMap x h) := by
  have pb := (A.sweep.fibers.cart (Sp.map A.Q.k.ψ)).pb
  have : Smooth A.Q.main.π := MorphismProperty.of_isPullback (P := @Smooth) pb A.sweep.transverse.smooth
  have := A.Q.closed
  have i : HolEmbedding (A.Q.arrow.an ((C₀).W.seat (A.pinOver x z))) :=
    A.Q.arrow.hom.holEmbedding_an A.Q.arrow.over
  let e := A.cart.anHomeomorph (A.over_fixed x h)
  have j : HolEmbedding e := by
    refine ⟨fun y => ⟨A.cart.regAt_anHomeomorph (A.over_fixed x h) y, e.symm,
      A.cart.regAt_anHomeomorph_symm (A.over_fixed x h) _, ?_⟩,e.isEmbedding⟩
    exact Eventually.of_forall e.symm_apply_apply
  exact j.comp i

#print axioms fixedEmbedding
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
