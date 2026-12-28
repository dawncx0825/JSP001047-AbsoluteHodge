module
public import Bridge.OrbitRealObserve

/-! Uniform punctured-line construction for the rational affine input.
The closed model, measuring family and exceptional number field are all
chosen before the base Hall. -/
@[expose] public noncomputable section
set_option maxHeartbeats 900000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable [Digit] [Analytic.Connectivity] [AnalyticMoves] [Resolution]
    [AnRegular] [Poincare] [BettiMarkingLaws] [MarkedGeneratorLaws]
    [ProjectivePolarizations] [GriffithsVariation]

theorem realize (wl : WeakLefschetz.Boundary)
    (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    {d : ℕ} (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ (F : Front d) (_ : F.A ≅ A)
      (O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d)
      (L : IntermediateField ℚ ℂ), FiniteDimensional ℚ L ∧
        ∀ H : Hall, L ≤ H.E → ∃ (P : O.D.Platform H) (Y : Output O P) (s : LineSource H),
          s = Y.source ∧ s.C = P.C := by
  obtain ⟨F,⟨e⟩,⟨O⟩⟩ := trials A wl hd dim
  obtain ⟨L,hL,h⟩ := supply O wl F.degree apart joined
  refine ⟨F,e,O,L,hL,fun H le => ?_⟩
  obtain ⟨P,⟨Y⟩⟩ := h H le
  exact ⟨P,Y,Y.source,rfl,rfl⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
