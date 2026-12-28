module
public import Bridge.OrbitRealShoreTune

/-! A genuine one-variable block and a rational inertia-fixed embedding in primitive coordinates. This statement does not assert Hodge or arithmetic compatibility of the embedding. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable [Digit] [Analytic.Connectivity] [AnalyticMoves] [Resolution] [AnRegular] [Poincare]
    [BettiMarkingLaws] [MarkedGeneratorLaws] [ProjectivePolarizations] [GriffithsVariation]

theorem realize_block (wl : WeakLefschetz.Compact)
    (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    {d : ℕ} (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ (F : Front d) (_ : F.A ≅ A)
      (O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d)
      (c : Bubble O.σ) (r : ℕ) (N : Nearby.Extension F.special F.pad.r)
      (L : IntermediateField ℚ ℂ),
      Nonempty (Arc.BoundaryJet c) ∧ 1 ∈ c.safe O.D.good ∧ c.val 1 = 0 ∧
      r ≠ 0 ∧ FiniteDimensional ℚ L ∧
      ∀ H : Hall, L ≤ H.E → ∃ (P : O.D.Platform H) (Y : Output O P),
        Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ ∧
        ∀ T : P.C.TangentialMarking, (∃ U, T.Tuning 0 Y.det.V U) ∧
          (∃ U, T.Block Y.source.V U) ∧ Nonempty (CuspMap Y N T) := by
  obtain ⟨F,e,O,c,r,L,j,ok,v,n,hL,h⟩ := realize_unipotent wl A hd dim
  obtain ⟨N⟩ := extend_special F
  refine ⟨F,e,O,c,r,N,L,j,ok,v,n,hL,fun H le => ?_⟩
  obtain ⟨P,Y,aux,adm,all⟩ := h H le
  refine ⟨P,Y,adm,fun T => ?_⟩
  obtain ⟨p,q,s⟩ := all T
  exact ⟨Shore.tune T Y.det.variation p,Shore.source_block Y.source T aux q,s N⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
