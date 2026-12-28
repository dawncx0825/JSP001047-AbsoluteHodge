module
public import Bridge.ScreenPPTwist
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedOrbitGrowth

/-! The actual and orbit filtrations differ by an invertible gauge with a strict exponential margin. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology
open scoped Matrix.Norms.Operator
open IteratedPeriods.Monodromy

variable [Digit] {W : Hall} {s : LineSource W}
  {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}
  {u : Ultrafilter ℕ} {k : LogScale u} {C : ℝ} {X : ℕ → W.Mark}
local notation "D" => logarithm (Cage.TangentialMarking.monC T s.V)

set_option maxHeartbeats 750000 in
theorem orbit_closeness (h : T.Tuning 0 s.V U) (hc : 0 < C)
    (hx : Tendsto X u (𝓝 W.zero)) (θ : ℕ → ℝ) :
    let A := OrbitFrame.variationExp u (ray k C θ) (D)
    let F := fuse u (fun i => (U.fiber (X i)).F)
    let G := fuse u (fun i => T.flag s.V (X i) (ray k C θ i))
    ∃ M : Matrix s.I s.I (UltraGerm u ℂ), IsUnit M ∧
      push M (push A.val F) = G ∧
      ∀ d, d < C → ∀ ξ r, MarginError k ξ d r (M - 1) := by
  intro A F G
  obtain ⟨K,_,e⟩ := lip_extension h
  let z := ray k C θ
  have ht := hx.prodMk_nhds (ray_q (k := k) hc θ)
  let P := fun (i : ℕ) (E : Matrix s.I s.I ℂ) =>
    ‖E - 1‖ ≤ K * Real.exp (-(C * k.height i)) ∧ T.flag s.V (X i) (z i) =
    monodromyShift (D) (z i) (push E (U.fiber (X i)).F)
  have ex : ∀ᶠ i in u, ∃ E, P i E := by
    filter_upwards [ht.eventually e] with i hi
    obtain ⟨E,b,g⟩ := hi (z i) rfl
    exact ⟨E,by simpa only [z,ray,strip,q_shift,norm_sectorW] using b,g⟩
  classical
  let E := fun i => if h : ∃ E, P i E then h.choose else 1
  have he : ∀ᶠ i in u, P i (E i) := by
    filter_upwards [ex] with i hi
    rw [show E i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  obtain ⟨M,hu,eq,err⟩ := twist_error (logarithm_nil (T.monC s.V)) hc θ
    (E := E) (k := k) (K := K) (he.mono fun _ hi => hi.1) F
  refine ⟨M,hu,eq.trans ?_,err⟩
  unfold F
  rw [← fuse_push]
  change push (matrixGerm u (fun i => NormedSpace.exp (z i • (D)))) _ = G
  rw [← fuse_push]
  exact fuse_congr (he.mono fun _ hi => hi.2.symm)

end AbsoluteHodge.Bridge.Disk.LineSource
