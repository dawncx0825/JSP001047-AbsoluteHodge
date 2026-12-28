module
public import Bridge.ScreenPPHop
public import Bridge.ScreenPPSeed

/-! A genuine boundary seed from a tuned block. Given coordinates of the right weights, transfer the vertical growth estimate to moving points and arbitrary angular sequences. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology Device
open Asymptotics

variable [Digit] {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem Digit.val W s.I}
    {S : Scale ℕ} (k : LogScale S.U) {C : ℝ} {wt : s.I → ℤ}

lemma vertical_growth (h : T.Tuning 0 s.V U) {a : ℤ} {v : s.I → ℂ}
    (hv : v ∈ (U.fiber W.zero).W a)
    (hc : 0 < C) {X : ℕ → W.Mark} (hx : Tendsto X S.U (𝓝 W.zero)) (θ : ℕ → ℝ) :
    (fun i => s.h.polar.choose.lengthSq
      (T.flag s.V (X i) (strip (sectorW (C * k.height i) (θ i)))) v) =O[S.U]
      (fun i => k.height i ^ (a : ℝ)) := by
  obtain ⟨b⟩ := tube_exists s.hc
  let z := fun i => sectorW (C * k.height i) (θ i)
  let c := C / (2 * Real.pi)
  have pos : 0 < c := by unfold c; positivity
  have eq (i) : (z i).im = c * k.height i := by
    change C * k.height i / (2 * Real.pi) = _
    unfold c
    ring
  have hz : Tendsto (fun i => (z i).im) S.U atTop :=
    (k.grows.const_mul_atTop pos).congr (fun i => (eq i).symm)
  have h₀ := fixed_length (halfPlane T _ _ b.good_center) (h.limit W.zero) hv
  have h₁ : (fun i => (z i).im ^ (a : ℝ)) =O[S.U] (fun i => k.height i ^ (a : ℝ)) := by
    apply ((isBigO_refl (fun i => k.height i ^ (a : ℝ)) (S.U : Filter ℕ)).const_mul_left
      (c ^ (a : ℝ))).congr' _ (EventuallyEq.refl ..)
    filter_upwards [k.grows.eventually (eventually_ge_atTop 0)] with i hi
    rw [eq,Real.mul_rpow pos.le hi]
  refine IsBigO.trans (isBigO_iff.mpr ⟨2,?_⟩) ((h₀.comp_tendsto hz).trans h₁)
  filter_upwards [b.compare T hx hz] with i hi
  simp only [Function.comp_apply, MumfordTate.Spec.Pairing.lengthSq,Real.norm_of_nonneg (norm_nonneg _)]
  exact hi v

theorem control (h : T.Tuning 0 s.V U) (hc : 0 < C) (total : ∑ i, wt i = 0)
    (coord : ∀ i, Pi.single i 1 ∈ (U.fiber W.zero).W (wt i)) : AtShore s T k C wt := by
  intro X hx θ
  exact tempered_of_length total fun i => vertical_growth k h (coord i) hc hx θ

variable [FullBand.Core] {J Z : Type} [Fintype J] [DecidableEq J]
    {k} {α lo hi : ℝ} {N : ℕ}
    {O : Type*} {b : ℕ → MarkedOrbitBranch W Z} (L : J → LineSource W)
    (G : O → ∀ z, ChartGrid (packetHours (blocks L) (family L) b) k N z) (j : J)

theorem live_border {T : (L j).C.TangentialMarking} {U : HodgeSystem Digit.val W (L j).I}
    (h : T.Tuning 0 (L j).V U) (wt : (L j).I → ℤ)
    (total : ∑ i, wt i = 0) (coord : ∀ i, Pi.single i 1 ∈ (U.fiber W.zero).W (wt i))
    (tr : S.Trace k) (hc : 0 < C) (hl : 0 < lo)
    (env : KEnv k (packetHours (blocks L) (family L) b) (charts L) N α)
    (cl : MarkedOrbitBranch.Clusters S.U b) :
    Border (atTurn (lo := lo) (hi := hi) (C := C) L G j h.reach wt) :=
  raw_border L G j h.reach wt tr hc hl env cl (control k h hc total coord)

end AbsoluteHodge.Bridge.Disk.LineSource
