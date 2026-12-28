module
public import Bridge.OrbitRealCentralGate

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

theorem realize_ramified (wl : WeakLefschetz.Boundary)
    (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    {d : ℕ} (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ (F : Front d) (_ : F.A ≅ A)
      (O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d)
      (c : Bubble O.σ), Nonempty (Arc.BoundaryJet c) ∧ 1 ∈ c.safe O.D.good ∧ c.val 1 = 0 ∧
        ∀ r : ℕ, r ≠ 0 → ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
          ∀ H : Hall, L ≤ H.E → ∃ (P : O.D.Platform H) (Y : Output O P) (s : LineSource H),
            s = Y.source ∧ s.C = P.C ∧ Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ ∧
              ∀ sp : F.Middle →ₗ[ℚ] Ordinary P, Specializes P sp →
                Function.Injective (transfer Y sp) := by
  obtain ⟨F,⟨e⟩,⟨O⟩⟩ := trials A wl hd dim
  obtain ⟨c,j,o,v,go⟩ := O.D.ramified_platform (show Odd F.pad.d from ⟨d,rfl⟩)
  refine ⟨F,e,O,c,j,o,v,fun r hr => ?_⟩
  obtain ⟨L,hL,h⟩ := go r hr
  refine ⟨L,hL,fun H le => ?_⟩
  obtain ⟨P,ok⟩ := h H le
  obtain ⟨Y⟩ := output O P wl F.degree apart joined
  exact ⟨P,Y,Y.source,rfl,rfl,ok,fun _ hp => faithful_transfer Y wl hp⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
