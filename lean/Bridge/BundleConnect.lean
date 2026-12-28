module
public import Bridge.BundleMark
public import Bridge.SeedAssemblyRel
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Betti SFT PeriodBounds.MarkedSystems
set_option maxHeartbeats 1200000

open Cell Matrix PeriodBounds.GeometricFamilies RankTest RankTest.Tate
variable {H : Hall} {n a : ℕ} {X : SchFT H.A}
  {b : Marking H (Fin n) (single X) (2*(a:ℤ))} {R : HodgeSystem 2 H (Fin n)}

theorem TestSlice.mark [Nonempty (Fin n)] (S : TestSlice X (2*a))
    (hx : Compatible (single X)) (hm : b.DefinesRail R) :
    ∃ (k : ℕ) (_ : Nonempty (Fin k)) (u : Marking S.D (Fin k) (single S.A) (2*(a:ℤ)))
      (Y : HodgeSystem 2 S.D (Fin k)), u.Lattice ∧ u.DefinesRail Y ∧
      Y.Integral ∧ Y.BettiIntegral ∧ ((middleTwist R a).pull S.F).SQ (middleTwist Y a) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  have hc := Along.isCart_singleCart S.back
  obtain ⟨b',h⟩ := BettiMarkingLaws.pull b S.F _ hc
  have hr := MarkedGeneratorLaws.rail_pull hx hc h hm
  have inj := S.inj
  rw [Nat.cast_mul,Nat.cast_ofNat] at inj
  obtain ⟨k,u,Y,g,l,r,j,t,mono⟩ := joint_mark (hx.pull hc) S.good hr S.g S.D.zero inj
  have ne : Nonempty (Fin k) := by
    by_contra! he
    have hi : Function.Injective g.β.mulVec := mono
    have hs : Subsingleton (Fin n → ℚ) := hi.subsingleton
    exact one_ne_zero (congrFun (hs.elim 1 0) (Classical.arbitrary _) : (1:ℚ) = 0)
  refine ⟨k,ne,u,Y,l,r,j,t,?_⟩
  simp only [middleTwist,HodgeSystem.pull_tensor,HodgeSystem.tate,HodgeSystem.pull_powers]
  exact mono.sq.tensor (HodgeSystem.SQ.refl _)

def ConnectedSeed : Prop :=
  ∀ (W : Hall), Function.Injective W.a →
  ∀ (Z : SchFT W.A) (a n : ℕ) [Nonempty (Fin n)]
    (b : Marking W (Fin n) (Cell.single Z) (2*(a:ℤ))) (A : HodgeSystem 2 W (Fin n)),
    0 < a → Smooth Z.π → IsAffine Z.X → (∀ z, Z.π.rdim z = 2*a) →
    PathConnectedSpace (Z.pt (W.seat (W.loc W.zero))) →
    Compatible (Cell.single Z) → b.Lattice → b.DefinesRail A →
    A.Integral → A.BettiIntegral →
    ∃ (D : Hall) (f : Pass D W), f.Pointed ∧ ((middleTwist A a).pull f).Seeded

theorem seed_connected (test : ConnectedSeed) : AffineSeed := by
  intro W _ Z a n hn b A pos sm aff dim ne hz _ rail _ _
  have := ne W.zero
  obtain ⟨S⟩ := test_slice Z (2*a) (by omega) dim
  obtain ⟨k,nk,u,Y,l,r,j,t,sq⟩ := S.mark hz rail
  obtain ⟨D,g,p,v⟩ := test S.D S.faithful S.A a k u Y pos S.smooth S.affine S.dim
    S.conn S.good l r j t
  refine ⟨D,S.F.comp g,S.pt.comp p,?_⟩
  rw [HodgeSystem.pull_comp]
  exact v.of_sq (sq.pull g)

#print axioms TestSlice.mark
#print axioms seed_connected
end AbsoluteHodge.Bridge.Affine

