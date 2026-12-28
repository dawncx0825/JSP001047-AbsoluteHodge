module
public import Bridge.OrbitRealPowerNil
public import Bridge.ScreenPPHalfPlane
import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits

/-! The untampered full variation, before taking any quotient, supplies an inertia power via the vertical period disk. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

open IteratedPeriods.Monodromy
variable {H : Hall} {C : Cage H} (T : C.TangentialMarking)
    {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {V : HodgeSystem p C.W I} {w : ℤ}

theorem plane_disk (h : V.IntegralVariation w) (x : H.Mark) :
    IsPolarizedPeriodDisk h.polar.choose w (T.monC V)
      (threshold (C.r (H.loc x))) (T.flag V x) := by
  have good (z : ℂ) (h : threshold (C.r (H.loc x)) < z.im) : C.Good x z :=
    (mem_sector_iff (C.r_pos T.cusp _) z).mpr h
  refine {
    integral := ⟨_,turn_change h.bettiIntegral _ _
      (T.loc_step (C.exists_good T.cusp H.zero).choose_spec)⟩
    isom := h.polar.choose_spec.isom _ _
      (T.loc_step (C.exists_good T.cusp H.zero).choose_spec)
    pure := fun z _ => h.polar.choose_spec.anti _
    step := fun z hz => ?_
    horizontal := fun z hz => ?_ }
  · unfold Cage.TangentialMarking.monC
    rw [T.mon_shift _ (good z hz)]
    exact shift_flag h.horizontal _ _ _
  · have g := LineSource.glass_atZ T (x := fun _ => x) (z := id)
      ⟨continuousAt_const,fun _ => analyticAt_const⟩ analyticAt_id (good z hz)
    exact h.horizontal _ _ g.cont g.hol

theorem power_choice (h : V.IntegralVariation w) :
    ∃ r : ℕ, r ≠ 0 ∧ IsNilpotent (((T.mon V.toArithmeticSystem)^r).val - 1) := by
  obtain ⟨r,hr,g⟩ := (plane_disk T h H.zero).quasiUnipotent
  exact ⟨r,hr.ne',(nil_rat _ _).mpr g⟩

end AbsoluteHodge.Bridge.Disk.Layers.Front
