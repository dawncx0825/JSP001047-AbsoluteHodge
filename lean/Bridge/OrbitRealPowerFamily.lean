module
public import Bridge.OrbitRealPowerBase

/-! Ramification, a common arithmetic base, and an actual inertia-fixed embedding over every resulting Hall. No limit filtration is assumed for the unipotence conclusions. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable [Digit] [Analytic.Connectivity] [AnalyticMoves] [Resolution] [AnRegular] [Poincare]
    [BettiMarkingLaws] [MarkedGeneratorLaws] [ProjectivePolarizations] [GriffithsVariation]

theorem realize_unipotent (wl : WeakLefschetz.Compact)
    (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    {d : ℕ} (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ (F : Front d) (_ : F.A ≅ A)
      (O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d)
      (c : Bubble O.σ) (r : ℕ) (L : IntermediateField ℚ ℂ),
      Nonempty (Arc.BoundaryJet c) ∧ 1 ∈ c.safe O.D.good ∧ c.val 1 = 0 ∧
      r ≠ 0 ∧ FiniteDimensional ℚ L ∧
      ∀ H : Hall, L ≤ H.E → ∃ (P : O.D.Platform H) (Y : Output O P),
        P.C.aux = 1 ∧ Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ ∧
        ∀ T : P.C.TangentialMarking, IsNilpotent (T.monC Y.det.V - 1) ∧
          IsNilpotent (T.monC Y.source.V - 1) ∧
          ∀ N : Nearby.Extension F.special F.pad.r, Nonempty (CuspMap Y N T) := by
  have wb : WeakLefschetz.Boundary := WeakLefschetz.Boundary.assemblyStep inferInstance inferInstance wl
  obtain ⟨F,⟨e⟩,⟨O⟩⟩ := trials A wb hd dim
  obtain ⟨c,⟨j⟩,o,v,go⟩ := O.D.ramified_aux (show Odd F.pad.d from ⟨d,rfl⟩)
  obtain ⟨E,hE,un⟩ := go 1 one_ne_zero
  obtain ⟨Q,_,a⟩ := un (fieldBase E) le_rfl
  obtain ⟨Z⟩ := output O Q wb F.degree apart joined
  obtain ⟨U⟩ := Q.C.exists_shaft Q.cusp
  obtain ⟨r,hr,nil⟩ := power_primitive Z U a
  obtain ⟨L,hL,h⟩ := go r hr
  refine ⟨F,e,O,c,r,L,⟨j⟩,o,v,hr,hL,fun H le => ?_⟩
  obtain ⟨P,hP,b⟩ := h H le
  obtain ⟨Y⟩ := output O P wb F.degree apart joined
  refine ⟨P,Y,hP,b,fun T => ⟨nil Y T b,?_,fun N => cusp_map Y N T wl j o hr b⟩⟩
  exact detector_nil T Y.det.V (Y.det.T.tensor (HodgeSystem.tate Digit.val H d)) (nil Y T b)

end AbsoluteHodge.Bridge.Disk.Layers.Front
