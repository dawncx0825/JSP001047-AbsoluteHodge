module
public import Bridge.OrbitRealPowerPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.LimitCalculus

/-! Vertical transport on the pulled back top character is trivial. Dualizing and twisting therefore preserve unipotence. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking)
    {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem down_sector (x : H.Mark) {z w : ℂ} (g : C.Good x z) (g' : C.Good x w) :
    (down C).lift (T.atZ x z) = (down C).lift (T.atZ x w) := by
  let D := sector (C.r (H.loc x))
  have := sector_simplyConnected (C.r_pos T.cusp (H.loc x))
  let f : C(D,C.W.Mark) := T.onSky.comp ⟨fun t => ⟨(x,t.val),t.property⟩,by fun_prop⟩
  let F := (down C).lift.comp f
  have hf (t : D) : H.loc (F t) = H.loc x := by
    refine ((down C).loc_lift _).trans ?_
    have a : (down C).toHom = C.baseHom := C.baseHom_anchored.exists_pointed.choose_spec.1
    rw [a]
    exact T.base x _ t.property
  let u : D := ⟨w,g'⟩
  have h : (F : D → H.Mark) = fun _ => F u :=
    H.covering.eq_of_comp_eq F.continuous continuous_const
      (funext fun t => (hf t).trans (hf u).symm) u rfl
  exact congrFun h ⟨z,g⟩

theorem mon_down (R : HodgeSystem p H I) :
    T.monC (R.pull (down C)) = 1 := by
  obtain ⟨z,hz⟩ := C.exists_good T.cusp H.zero
  have refl (a b : H.Mark) (e : H.loc a = H.loc b) (k : a = b) :
      R.shift a b e = 1 := by subst b; exact R.shift_rfl _
  unfold Cage.TangentialMarking.monC
  rw [T.mon_shift _ hz,HodgeSystem.pull_toArithmeticSystem,ArithmeticSystem.pull_shift,
    refl _ _ _ (down_sector T _ hz hz.step),Units.val_one,Matrix.map_one _ (map_zero _) (map_one _)]

theorem detector_nil (V : HodgeSystem p C.W I) (R : HodgeSystem p H J)
    (h : IsNilpotent (T.monC V - 1)) :
    IsNilpotent (T.monC (V.dual.tensor (R.pull (down C))) - 1) := by
  rw [T.monC_tensor,T.monC_dual,mon_down]
  exact SchwarzBounds.Limit.tensor_unip (SchwarzBounds.Limit.dual_unip h)
    (by rw [sub_self];exact IsNilpotent.zero)

end AbsoluteHodge.Bridge.Disk.Layers.Front
