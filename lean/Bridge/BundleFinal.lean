module
public import Bridge.BundleConnect
public import Bridge.ChartResult
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleClosure

/-! Reduction of the whole problem to comparison on a connected input.
The cycle condition and Betti specialization are supplied by connected_model. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 2600000

namespace Pencil
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open IteratedPeriods Disk Disk.Shore RankTest RankTest.Tate

def ConnectedComparison : Prop :=
  ∀ (H : Hall), Function.Injective H.a →
  ∀ (M : AffineCompactification H.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking H (Fin n) (Cell.single M.U) (2*(a:ℤ))) (R : HodgeSystem 2 H (Fin n)),
    0 < a → ∀ e : 2*(a:ℤ) = (M.d : ℤ), IsAffine M.U.X →
    PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero))) →
    b.Lattice → b.DefinesRail R → R.Integral → R.BettiIntegral →
    ∀ A : PencilModel H M a, RelatedCycles A →
    ∃ (sp : Before (i := 2*(a:ℤ)) A) (z : ℂ),
      NearSpecial A sp z ∧ Remaining b e A (middleTwist R a) sp z

theorem connected_seed_of_comparison (test : ConnectedComparison) : ConnectedSeed := by
  intro W _ Z a n hn b A pos sm aff dim co hz lat rail j k
  obtain ⟨H,f,M,c,x,pt,hi,d,af,_,l,r⟩ := framed_marking dim hz lat rail
  have eq : (Sp.map f.ψ).pt (H.seat (H.loc H.zero)) = W.seat (W.loc W.zero) :=
    f.seatOfEq ((f.loc_lift H.zero).symm.trans (congrArg W.loc pt))
  have pc : PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero))) :=
    (x.ptHomeo eq).symm.surjective.pathConnectedSpace (x.ptHomeo eq).symm.continuous
  have e : 2*(a:ℤ) = (M.d : ℤ) := by omega
  obtain ⟨L,cycles,_⟩ := connected_model M pos hi e
  obtain ⟨sp,z,near,cmp⟩ := test H hi M a n c (A.pull f) pos e af pc l r
    (j.pull f) (k.pull f) L cycles
  have h := at_boundary_near c e L _ (supply_of_cycles L e cycles) near cmp
  let := GriffithsVariation.holds
  let := HorizontalClosure.holds
  have hor := (GriffithsVariation.horizontal (Compatible.single M.toSnPair) r).tensor
    (HodgeSystem.Horizontal.powers 2 H Unit a)
  obtain ⟨D,g,p,u⟩ := AtBoundary.realize M c e h hor
  refine ⟨D,f.comp g,pt.comp p,?_⟩
  rw [HodgeSystem.pull_comp]
  simpa only [middleTwist,HodgeSystem.pull_tensor,HodgeSystem.tate,HodgeSystem.pull_powers] using u

theorem absolute_of_connected_comparison (h : ConnectedComparison) : JSP001047 :=
  absolute_of_affine_seed (seed_connected (connected_seed_of_comparison h))

#print axioms connected_seed_of_comparison
#print axioms absolute_of_connected_comparison
end Pencil
end AbsoluteHodge.Bridge.Affine

