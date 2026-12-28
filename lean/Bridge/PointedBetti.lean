module
public import Bridge.RationalMeasurement
public import Bridge.OrbitRealSpecializes
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

/-! Retain the injective Betti specialization over a pointed base with prescribed coordinates. -/
public section
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
variable [Digit]
attribute [local instance] Analytic.Connectivity.assembled AnalyticMoves.assembled AnRegular.assembled

theorem pointed_betti
    (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt ratCx)]
    {d : ℕ} (hd : 0 < d) (dim : ∀ x, A.π.rdim x = 2*d) :
    ∃ (F : Front d) (_ : F.A ≅ A)
      (O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d)
      (c : Bubble O.σ), Nonempty (Arc.BoundaryJet c) ∧ 1 ∈ c.safe O.D.good ∧ c.val 1 = 0 ∧
        ∀ r : ℕ, r ≠ 0 → ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
          ∀ (H : Hall) {ι : Type} [Finite ι] (x : ι → ℂ),
          ∃ (D : Hall) (g : Pass D H), g.Pointed ∧ Function.Injective D.a ∧ L ≤ D.E ∧
            (∀ i, x i ∈ Set.range D.a) ∧ ∃ (P : O.D.Platform D) (Y : Output O P) (s : LineSource D),
            s = Y.source ∧ s.C = P.C ∧ Centered.Admits (Arc.wind c r) (Cuts.stage P.C) P.χ ∧
              ∃ sp : F.Middle →ₗ[ℚ] Ordinary P, Specializes P sp ∧
                Function.Injective (transfer Y sp) := by
  let := Resolution.assembled
  let := Poincare.assembled
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  let := projective_glow
  let := GriffithsVariation.holds
  obtain ⟨F,e,O,c,j,o,v,go⟩ := realize_betti WeakLefschetz.Compact.assembled A hd dim
  refine ⟨F,e,O,c,j,o,v,fun r hr => ?_⟩
  obtain ⟨L,hL,h⟩ := go r hr
  refine ⟨L,hL,?_⟩
  intro H ι _ x
  obtain ⟨D,g,hg,hi,le,hx⟩ := with_constants H L x
  exact ⟨D,g,hg,hi,le,hx,h D le⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
