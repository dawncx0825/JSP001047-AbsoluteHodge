module
public import Bridge.CuspHorizontal

/-! A sequence at each generic marking suffices. The output works for
every marking and every sequence going to the cusp. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 1500000

variable {p : ℕ} [Fact p.Prime] {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : HodgeSystem p H I} {V : HodgeSystem p C.W J} {B : Matrix J I ℂ}

theorem approach_everywhere (pol : V.IntegralVariation 0)
    (nil : IsNilpotent (T.monC V - 1)) (hor : X.Horizontal)
    (test : ∀ x, Function.Injective (H.loc x) →
      ∃ w : ℕ → ℂ, Tendsto (fun k => (w k).im) atTop atTop ∧
        Approaches (X.fiber x) (T.monC V) (T.flag V x) B w)
    (x : H.Mark) (w : ℕ → ℂ) (hw : Tendsto (fun k => (w k).im) atTop atTop) :
    Approaches (X.fiber x) (T.monC V) (T.flag V x) B w := by
  obtain ⟨A,h⟩ := tune T pol nil
  intro j v hv
  have near : Tendsto w atTop (comap Complex.im atTop) := tendsto_comap_iff.mpr hw
  have g := ((h.limit x).extend.convergesByGauges one_pos).comp near
  apply g.exists_vector_tendsto
  suffices e : ((X.fiber x).F j).map B.mulVecLin ≤ (A.fiber x).F j from e ⟨v,hv,rfl⟩
  refine dense_flag hor (tuning_moving h) B j ?_ x
  intro y hy
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨z,hz,hf⟩ := test y hy
  have nz : Tendsto z atTop (comap Complex.im atTop) := tendsto_comap_iff.mpr hz
  obtain ⟨u,hu,mem⟩ := hf j a ha
  exact (((h.limit y).extend.convergesByGauges one_pos).comp nz).mem_of_tendsto hu mem

#print axioms approach_everywhere
end AbsoluteHodge.Bridge.Disk.Shore
