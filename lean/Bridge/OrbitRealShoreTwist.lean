module
public import Bridge.OrbitRealShoreRepeat

/-! Rank-one twists commute with tangential specialization. The complex calculation uses only functoriality for an isomorphism of filtered fibers. -/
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

theorem twist_tuning (h : T.Tuning 0 V A)
    (v : (V.tensor (R.pull (down C))).IntegralVariation 0)
    (e : ∀ x, (R.fiber x).W 0 = ⊤ ∧ (R.fiber x).F 0 = ⊤) :
    T.Tuning 0 (V.tensor (R.pull (down C))) (A.tensor R) := by
  obtain ⟨Y,t⟩ := tune T v (by
    rw [T.monC_tensor,Layers.Front.mon_down]
    exact SchwarzBounds.Limit.tensor_unip h.nil (by rw [sub_self]; exact IsNilpotent.zero))
  refine ⟨t.waltz, ⟨fun x z hx y z' hy σ E r hp => ?_⟩, fun x => ?_⟩
  · simp only [HodgeSystem.tensor_toArithmeticSystem,HodgeSystem.pull_toArithmeticSystem,
      ArithmeticSystem.tensor_tr]
    rw [h.reach.via x z hx y z' hy σ E r hp,
      (character_reach T R.toArithmeticSystem).via x z hx y z' hy σ E r hp]
  · have m : (A.fiber x).IsHom (Y.fiber x) (repeatMatrix I J) := by
      refine (h.limit x).isHom (t.limit x) (repeat_morphism (M := A.fiber x) (e x)).rat ?_ ?_
      · rw [T.monC_tensor,Layers.Front.mon_down]; exact repeat_comm _
      · exact Filter.Eventually.of_forall fun z => (repeat_morphism
          (M := V.fiber (T.atZ x z)) (e ((down C).lift (T.atZ x z)))).map_F
    rw [HodgeSystem.tensor_fiber,repeat_eq (e x) m]
    exact t.limit x

end AbsoluteHodge.Bridge.Disk.Shore
