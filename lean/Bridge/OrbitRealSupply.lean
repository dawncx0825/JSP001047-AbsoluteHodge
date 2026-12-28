module
public import Bridge.OrbitRealTwisted
public import Bridge.OrbitRealPlatform
public import Bridge.OrbitRealCompact
public import Bridge.OrbitRealDetectLayers

/-! From a compactified measuring pencil to a punctured-line source
over every Hall containing a fixed number field. Both markings, the
quotient morphism, and the generating top character are retained. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1000000
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry CategoryTheory Limits Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable [Digit] [Analytic.Connectivity] [AnalyticMoves]
    {F : Farm} {X : SchFT ℚ} {B : Scheme.{0}} {α : F.X.X ≅ X.X ⨯ B}
    {d : ℕ} {a a' : Sp ℚ ⟶ B} (O : Tests α a a' d)
    {H : Hall} (P : O.D.Platform H)

structure Output where
  rank : ℕ
  m : Marking P.C.W (Fin rank) (single P.M.main) F.r
  R : HodgeSystem Digit.val P.C.W (Fin rank)
  lattice : m.Lattice
  marked : m.DefinesRail R
  twisted : (R.tensor (HodgeSystem.tate Digit.val P.C.W d)).IntegralVariation 0
  det : Projection.Detector P.M P.b m P.e (O.L.Z.baseChange (Cuts.base H)) R d

def Output.source {O : Tests α a a' d} {P : O.D.Platform H} (Y : Output O P) :
    LineSource H := by
  have := Y.det.nonzero
  exact LineSource.of_top Y.det.variation Y.det.integral Y.det.betti Y.det.generates P.cusp P.large

variable [Resolution] [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
    [ProjectivePolarizations] [GriffithsVariation]

theorem output (wl : WeakLefschetz.Boundary) (r : F.r = 2*d)
    (miss : Disjoint (Set.range a') (Set.range a)) (path : Joined (a.pt ratCx) (a'.pt ratCx)) :
    Nonempty (Output O P) := by
  have hp : IsProjective P.M.main.π :=
    Projection.projective P.M.slice (Cuts.base P.C.W)
  obtain ⟨rank,m,R,hm,hR,ht⟩ := marked_twist Digit.val (H := P.C.W) (Y := P.M.main)
    P.M.slice.smooth hp (r := F.r) (d := d) (by omega)
  obtain ⟨G⟩ := detector O P.M P.b m hR P.e P.vert
    wl P.sharp P.cap ht r P.frame (Cuts.base H) P.zero miss path
  exact ⟨⟨rank,m,R,hm,hR,ht,G⟩⟩

theorem supply (wl : WeakLefschetz.Boundary) (r : F.r = 2*d)
    (miss : Disjoint (Set.range a') (Set.range a)) (path : Joined (a.pt ratCx) (a'.pt ratCx)) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
      ∀ H : Hall, L ≤ H.E → ∃ P : O.D.Platform H, Nonempty (Output O P) := by
  obtain ⟨L,hL,go⟩ := O.D.platform (show Odd F.d from ⟨d,by rw [Farm.d,r]⟩)
  refine ⟨L,hL,fun H le => ?_⟩
  obtain ⟨P⟩ := go H le
  exact ⟨P,output O P wl r miss path⟩

end AbsoluteHodge.Bridge.Disk.Layers
