module
public import Bridge.ScreenPPReorbit
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Seed

/-! Integral reframing preserves tangential arithmetic specialization, unipotence and the limit system. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open PeriodBounds.SchwarzBounds MumfordTate.Spec IteratedPeriods.Monodromy OrbitFrame

variable {n : Type} [DecidableEq n] [Fintype n]
    {p : ℕ} [Fact p.Prime] {W : Hall} {C : Cage W}
    {T : C.TangentialMarking} {V : HodgeSystem p C.W n} {U : HodgeSystem p W n}
local notation "betti" => GeneralLinearGroup.map (algebraMap ℚ ℂ)
local notation "gl" => GeneralLinearGroup.map (Int.castRingHom ℚ)

theorem reframe_mon (T : C.TangentialMarking) (V : HodgeSystem p C.W n) (g : GL n ℚ) :
    T.mon (reframe V g).toArithmeticSystem = g⁻¹ * T.mon V.toArithmeticSystem * g := rfl

lemma reframe_limit (g : GL n ℚ) {x : W.Mark}
    (h : Limit 0 (T.monC V) (T.flag V x) (U.fiber x)) :
    Limit 0 (T.monC (reframe V g)) (T.flag (reframe V g) x) ((reframe U g).fiber x) := by
  have e : (betti g).val * T.monC (reframe V g) = T.monC V * (betti g).val :=
    reframe_shift g V _ _ (T.loc_step (C.exists_good T.cusp W.zero).choose_spec)
  have t : IsUnipotentCover (T.monC V) 1 := ⟨one_pos,by simpa using h.unip⟩
  have t' := t.of_injective e (mulVec_injective_of_isUnit (betti g).isUnit)
  have l := logarithm_intertwine t'.quasi t.quasi e
  refine ⟨by simpa using t'.2,?_,?_⟩
  · intro i
    change ((U.fiber x).W i).comap (betti g).val.mulVecLin = _
    rw [h.weight,switch_mw _ l]
  · have q : T.flag (reframe V g) x = fun z => push (betti g).inv (T.flag V x z) :=
      funext fun z => reframe_F g V _
    rw [q,reframe_F]
    exact switch_extend _ l (logarithm_nil _) (logarithm_nil _) h.extend

theorem reframe_tuning (D : GL n ℤ) (h : T.Tuning 0 V U) :
    T.Tuning 0 (reframe V (gl D)) (reframe U (gl D)) := by
  refine ⟨reframe_variation D h.waltz,⟨?_⟩,fun x => reframe_limit _ (h.limit x)⟩
  intro x z hx y w hy σ hxy r hr
  exact congrArg (fun M => (GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (gl D))⁻¹ * M *
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (gl D)) (h.reach.via x z hx y w hy σ hxy r hr)

end AbsoluteHodge.Bridge.Disk
