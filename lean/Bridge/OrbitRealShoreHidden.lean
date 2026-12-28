module
public import Bridge.OrbitRealShoreTwist

/-! Any inertia-trivial subquotient of the primitive limit yields a seeded dual after the same top twist. -/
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
    {K : Type} [Fintype K] [DecidableEq K] {X : HodgeSystem p H K}

omit [Unique J] in
theorem trivial_mon (T : C.TangentialMarking) (U : ArithmeticSystem p H J) :
    T.mon (U.pull (down C)) = 1 := by
  obtain ⟨z,hz⟩ := C.exists_good T.cusp H.zero
  have refl (a b : H.Mark) (e : H.loc a = H.loc b) (k : a = b) :
      U.shift a b e = 1 := by subst b; exact U.shift_rfl _
  rw [T.mon_shift _ hz,ArithmeticSystem.pull_shift,
    refl _ _ _ (Layers.Front.down_sector T _ hz hz.step)]

theorem seeded [Nonempty I] (a : C.aux = 1) (l : C.large)
    (h : T.Tuning 0 V A)
    (v : (V.dual.tensor (R.pull (down C))).IntegralVariation 0)
    (g : C.Generates (V.dual.tensor (R.pull (down C))))
    (u : X.Hidden A (T.mon V.toArithmeticSystem)) : (X.dual.tensor R).Seeded := by
  have b : T.Block (V.dual.tensor (R.pull (down C))) (A.dual.tensor R) :=
    ⟨a,l,twist_tuning (dual_tuning h) v (generated_line h.waltz g),g⟩
  apply HodgeSystem.seeded_of_hidden b
  rw [HodgeSystem.tensor_toArithmeticSystem,HodgeSystem.pull_toArithmeticSystem,
    HodgeSystem.dual_toArithmeticSystem,T.mon_tensor,T.mon_dual,trivial_mon]
  exact u.dual.tensor (HodgeSystem.SQ.refl R).hidden

end AbsoluteHodge.Bridge.Disk.Shore
