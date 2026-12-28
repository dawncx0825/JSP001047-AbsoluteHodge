module
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecenteringSystem
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.TailBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterTemperatures

/-! For a fixed state it suffices to use the compact tail estimate
on its singleton. The ceiling is uniform over the recentering offset. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration Filter Arena
open Schanuel.Circuit Schanuel.CAT Schanuel.ShiftedLattice Visor
attribute [local instance] clipTail

theorem initial_bound [Arena.Facts] : InitialBoundLaw := by
  intro _ _ t R
  let D := 2 * |R|
  let H := |R| + t.width
  have hd : 0 ≤ D := by unfold D; positivity
  have hh : 0 ≤ H := add_nonneg (abs_nonneg _) t.width_nonneg
  refine ⟨40*H*√D+1, by positivity, fun ε he => ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with k hk F policy laws temp eq
  intro X _ _ hwidth J hJ hR x caps r
  have large : 1 < F.k := eq.symm ▸ hk
  have hw : width X ≤ D * Real.log F.k :=
    hwidth.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) (Real.log_pos large).le)
  have hc : Caps 0 H (F.A.shift x (J - t.l)) :=
    (debut_caps hJ caps).mono le_rfl (add_le_add_left (hR.trans (le_abs_self R)) _)
  let y := debut r.G t J x
  have hy : r.G.ShearControl y 0 H := ⟨r.G.record_lower le_rfl hc,r.G.record_upper hc⟩
  have tail := Visor.compactTail large r hd hh hw
    (isCompact_singleton (x := y)) (by simpa using hy) he
  filter_upwards [tail] with c hc'
  have h := hc' y (Set.mem_singleton y)
  unfold Visor.floorState ThermalInput.sheet at h
  rw [F.flask_zero] at h
  exact h.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (uMac_pos large _).le) le_rfl
end AbsoluteHodge.Bridge.K1
