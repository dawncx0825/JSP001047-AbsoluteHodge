module
public import Bridge.TateBase
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]


open Cell Module
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
local notation "N" => numberPoint E

-- Specialize the covering argument of ArithmeticOrbits/Packets/Construction.
theorem one_mark (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    Subsingleton (numberPoint E).Mark := by
  let H := numberPoint E
  have h : Function.Surjective (algebraMap H.E H.A) := Function.surjective_id
  have : Subsingleton H.Pt := by
    refine ⟨fun x y => Sol.ext ?_⟩
    intro v
    obtain ⟨w,rfl⟩ := h v
    rw [x.commutes,y.commutes]
  exact ⟨fun x y => congrFun (H.covering.eq_of_comp_eq continuous_id continuous_const
    (Subsingleton.elim _ _) y rfl) x⟩

theorem at_origin {A B : HodgeSystem 2 N I}
    (b : A.fiber (N).zero = B.fiber (N).zero)
    (g : ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ ((N).loc (N).zero a) = (N).loc (N).zero a),
      A.tr (N).zero (N).zero ((N).via σ.toRingHom k) =
        B.tr (N).zero (N).zero ((N).via σ.toRingHom k)) : A = B := by
  have := one_mark E
  have inj : Function.Injective ((N).loc (N).zero) := by
    rw [Hall.loc_zero]
    exact (algebraMap E ℂ).injective
  apply HodgeSystem.ext
  · apply ArithmeticSystem.ext
    · funext x y r
      obtain rfl := Subsingleton.elim (N).zero x
      obtain rfl := Subsingleton.elim (N).zero y
      obtain ⟨σ,k,e⟩ := (N).via_full inj inj r
      rw [← e]
      exact g σ k
    · funext x y e
      obtain rfl := Subsingleton.elim x y
      rw [ArithmeticSystem.shift_rfl,ArithmeticSystem.shift_rfl]
  · funext x
    rw [Subsingleton.elim x (N).zero]
    exact b

theorem at_point {Y : SchFT (N).A} {i j : ℤ} (h : Compatible (single Y))
    (b : Basis Unit ℚ ((single Y).HB ((N).seat ((N).loc (N).zero)) ℚ i))
    (arch : ∀ T, FitsMHS _ b T → T = MHS.step Unit (-j))
    (arith : ∀ (m : Marking N Unit (single Y) i) (A : ArithmeticSystem 2 N Unit),
      m.b (N).zero = b → m.DefinesArithmeticTransport A →
      ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ ((N).loc (N).zero a) = (N).loc (N).zero a),
      A.tr (N).zero (N).zero ((N).via σ.toRingHom k) =
        scalarPadic Unit ((N).chi 2 ((N).via σ.toRingHom k) ^ j)) :
    Piece Y i (line N j) := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  obtain ⟨m,e,_⟩ := BettiMarkingLaws.marking (BettiMarkingLaws.solid h) (N).zero b
  obtain ⟨A,r,_⟩ := MarkedGeneratorLaws.rail 2 h m
  have a : FitsMHS _ (m.b (N).zero) (A.fiber (N).zero) := r.mhs (N).zero
  rw [e] at a
  have eq : A = line N j := at_origin (arch _ a) (arith m _ e r.toDefinesArithmeticTransport)
  rw [← eq]
  exact Piece.of_rail h r

#print axioms at_point
end AbsoluteHodge.Bridge.RankTest.Tate
