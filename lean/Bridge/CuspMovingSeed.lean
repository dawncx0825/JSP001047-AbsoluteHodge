module
public import Bridge.CuspMoving

/-! From the two specializations to a seed, allowing the cohomology
of the central fiber to vary. The negative weight test is at one point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies Puiseux
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Unique L]
    {X : HodgeSystem p H I} {Y : HodgeSystem p C.W J}
    {V : HodgeSystem p C.W K} {R : HodgeSystem p H L}
    {s : H.Mark} {z : ℂ} {d : ℤ}

theorem negative_move (X : HodgeSystem p H I) (s t : H.Mark)
    (M : Matrix J J ℂ) (B : Matrix J I ℂ)
    (h : NegativeLifts (X.fiber s) M B) : NegativeLifts (X.fiber t) M B := by
  intro a ha v hv
  rw [X.weight t s] at hv
  exact h a ha v hv

theorem moving_seed [Nonempty K] (aux : C.aux = 1) (big : C.large)
    (pol : V.IntegralVariation 0) (nil : IsNilpotent (T.monC V - 1))
    (dual : (V.dual.tensor (R.pull (down C))).IntegralVariation 0)
    (gen : C.Generates (V.dual.tensor (R.pull (down C))))
    (hs : Function.Injective (H.loc s)) (hz : C.Good s z)
    (q : (Y.tensor (HodgeSystem.tate p C.W d)).Map V)
    {B : Matrix J I ℚ} (test : FiniteSquare T s z X Y B)
    (inj : Function.Injective (projected q B).mulVec)
    (fix : (T.mon V.toArithmeticSystem).val * projected q B = projected q B)
    (neg : NegativeLifts ((X.tensor (HodgeSystem.tate p H d)).fiber s)
      (T.monC V) ((projected q B).map (algebraMap ℚ ℂ)))
    (app : ∀ x, ∃ w : ℕ → ℂ, Tendsto (fun k => (w k).im) atTop atTop ∧
      Approaches ((X.tensor (HodgeSystem.tate p H d)).fiber x)
        (T.monC V) (T.flag V x) ((projected q B).map (algebraMap ℚ ℂ)) w) :
    ((X.tensor (HodgeSystem.tate p H d)).dual.tensor R).Seeded := by
  obtain ⟨A,h⟩ := tune T pol nil
  have fixed : T.monC V * (projected q B).map (algebraMap ℚ ℂ) =
      (projected q B).map (algebraMap ℚ ℂ) := by
    rw [Cage.TangentialMarking.monC,← Matrix.map_mul,fix]
  let i : (X.tensor (HodgeSystem.tate p H d)).Map A :=
    ⟨projected q B,moving_transport h hs hz q test,fun x => by
      obtain ⟨w,hw,along⟩ := app x
      exact hom_of_along (h.limit x) (isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩)
        fixed (negative_move _ s x _ _ neg) hw along⟩
  have mono : i.Mono := inj
  exact seeded aux big h dual gen (mono.hidden fix)

#print axioms moving_seed
end AbsoluteHodge.Bridge.Disk.Shore
