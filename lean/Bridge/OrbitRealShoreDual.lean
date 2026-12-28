module
public import Bridge.OrbitRealShoreCharacter

/-! Dualize an effective tuning without assuming the global PolarizationLaws package. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Unique J]

    {V : HodgeSystem p C.W I} {A : HodgeSystem p H I} {R : HodgeSystem p H J}

theorem dual_tuning (h : T.Tuning 0 V A) : T.Tuning 0 V.dual A.dual := by
  obtain ⟨Y,g⟩ := tune T (inverse_variation h.waltz) (by
    rw [T.monC_dual]; exact SchwarzBounds.Limit.dual_unip h.nil)
  refine ⟨g.waltz, ⟨fun x z hx y z' hy σ e r hp => ?_⟩, fun x => ?_⟩
  · simp only [HodgeSystem.dual_toArithmeticSystem, ArithmeticSystem.dual_tr]
    rw [h.reach.via x z hx y z' hy σ e r hp]
  · have l := g.limit x
    rw [show (0:ℤ) = -0 from by simp] at l
    rw [T.monC_dual] at l ⊢
    rw [HodgeSystem.dual_fiber, SchwarzBounds.Limit.dual_eq (w := 0) (h.limit x) l]
    simpa using l

theorem generated_line [Nonempty I] (h : V.IntegralVariation 0)
    (g : C.Generates (V.dual.tensor (R.pull (down C)))) (x : H.Mark) :
    (R.fiber x).W 0 = ⊤ ∧ (R.fiber x).F 0 = ⊤ := by
  obtain ⟨v,hv,hn⟩ := generates_nonzero g
  rw [HodgeSystem.pull_tensor,HodgeSystem.pull_dual,← HodgeSystem.pull_comp,down_gate,
    HodgeSystem.pull_id] at hv
  obtain ⟨f,hf⟩ := map_of_guards hv hn
  exact line_zero (h.pull C.gate) f hf x

end AbsoluteHodge.Bridge.Disk.Shore
