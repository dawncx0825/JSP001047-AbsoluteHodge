module
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.PeriodComparison
public import OAI.NumberTheory.Transcendence.Geo.PD.SupportGauge

/-! The geometric étale action at a fixed, possibly transcendental,
embedding is itself a gauge. No assertion about periods is required. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Reading
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open OAI.NumberTheory.Transcendence Cell Groups MumfordTate Arith.Local
open PeriodRelations.FiniteMeasurement
variable {k : Type} [Field k] {s : k →+* ℂ} {σ : GalC}
    (p : Nat.Primes) (h : ∀ x, σ (s x) = s x) [ArtinKit]
set_option maxHeartbeats 1800000

def coords : Gauge.Coords s where
  Frame X i n := X.BBasis s i n
  exists_frame X i := by
    have := HBFinite.finite X (Sp.pt s) i ℚ
    exact ⟨.of _,⟨Module.finBasis ℚ _⟩⟩
  b b := b
  mat b := signal p h b b
  pull f a b := by
    rw [← Along.pullMat_vert]
    exact signal_pull p _ h h _ _ a b a b
  shift e a b := signal_shift p e h a b a b
  cross e a b c := signal_cross p e h a b c a b c

abbrev action := (coords p h).gauge

theorem matrix {X : Cell (SchFT k)} {i : ℤ} {n : Type} [Fintype n] [DecidableEq n]
    (b : X.BBasis s i n) :
    (action p h).gl X i b = signal p h b b :=
  (coords p h).gl_gauge (X := X) (i := i) (m := .of n) b

#print axioms matrix
end AbsoluteHodge.Bridge.Affine.Reading

