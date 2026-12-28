module
public import Bridge.SeedDualSupply
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizationOperations

/-! Apply a single dual embedding directly. The source already includes
the Tate normalization. A generated dual or a generated twist containing the unit works. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory Matrix Filter
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies Puiseux
open Disk Disk.Shore AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2500000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C : Cage W} {T : C.TangentialMarking} {V : HodgeSystem 2 C.W J}

/-- Conditions on the specified rational columns before passing to the limit. -/
structure DualTest (X : HodgeSystem 2 W I) (T : C.TangentialMarking)
    (V : HodgeSystem 2 C.W J) (s : W.Mark) (z : ℂ) (B : Matrix J I ℚ) : Prop where
  aux : C.aux = 1
  large : C.large
  pol : V.IntegralVariation 0
  nil : IsNilpotent (T.monC V - 1)
  gen : DualSupply C V
  good : C.Good s z
  fixed : (T.mon V.toArithmeticSystem).val * B = B
  ar : ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc s a) = W.loc s a)
      (r : C.W.Route (C.W.loc (T.atZ s z)) (C.W.loc (T.atZ s z))),
      Transports (C.setting s z) (C.setting s z) σ.toRingHom r →
      (V.tr (T.atZ s z) (T.atZ s z) r).val * B.map (algebraMap ℚ ℚ_[2]) =
        B.map (algebraMap ℚ ℚ_[2]) * (X.dual.tr s s (W.via σ.toRingHom k)).val
  neg : NegativeLifts (X.dual.fiber s) (T.monC V) (B.map (algebraMap ℚ ℂ))
  flag : ∀ x, Function.Injective (W.loc x) → ∃ w : ℕ → ℂ, Tendsto (fun k => (w k).im) atTop atTop ∧
    Approaches (X.dual.fiber x) (T.monC V) (T.flag V x) (B.map (algebraMap ℚ ℂ)) w

theorem DualTest.seeded {X : HodgeSystem 2 W I} {s : W.Mark} {z : ℂ} {B : Matrix J I ℚ}
    (d : DualTest X T V s z B) (hs : Function.Injective (W.loc s))
    (hor : X.dual.Horizontal) (inj : Function.Injective B.mulVec) : X.Seeded := by
  obtain ⟨A,h⟩ := tune T d.pol d.nil
  have fix : T.monC V * B.map (algebraMap ℚ ℂ) = B.map (algebraMap ℚ ℂ) := by
    rw [Cage.TangentialMarking.monC,← Matrix.map_mul,d.fixed]
  let i : X.dual.Map A :=
    ⟨B,generic_transport (R := X.dual) h.reach hs d.good _ d.ar,fun x => by
      obtain ⟨w,hw,_⟩ := d.flag s hs
      have along := approach_everywhere d.pol d.nil hor d.flag x w hw
      exact hom_of_along (h.limit x) (isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩)
        fix (negative_move X.dual s x _ _ d.neg) hw along⟩
  have mono : i.Mono := inj
  exact d.gen.seeded d.aux d.large h (mono.hidden d.fixed)

#print axioms DualTest.seeded
end AbsoluteHodge.Bridge.RankTest.Tate
