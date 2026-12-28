module
public import Bridge.GridIntegral
public import Bridge.ScreenPPOrbitHorizontal

/-! Use the same grid on the analytic and arithmetic sides of the comparison. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open Filter Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology
open OrbitFrame ArithmeticOrbits

attribute [local instance] binary FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
variable {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    {n : Type} [Fintype n] [DecidableEq n] {Y : HodgeSystem 2 W n}

variable {J : Type} [Fintype J] [DecidableEq J] (L : J → LineSource W)

def Offers (N : ℕ) (f : Ultrafilter ℕ) : Prop :=
  ∀ (Z : Type) [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → W.A), Algebra.adjoin W.E (Set.range v) = ⊤ →
    ∃ U ∈ 𝓝 W.zero, ∃ r,
    ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch W Z},
    Scheduled f v α U r S k b →
    ∀ env : KEnv k (packetHours (blocks L) (family L) b) (charts L) N α,
    let d := packetHours (blocks L) (family L) b
    ∀ (G : Choices d (Ultrafilter.of atTop) → ∀ z, ChartGrid d k N z)
      (gr : Grids (Ultrafilter.of_le _) env.big G),
      (∃ R : ℝ, ∀ w : World (ChartGrid.devices (charts L) G hi) lo, w.tint.c < R) →
      CastSupply gr (charts L) hi α

variable [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]
    (j : J) {D : (L j).C.TangentialMarking}
    {A : HodgeSystem 2 W (L j).I} {w : (L j).I → ℤ} {u : n → ℤ}

set_option maxHeartbeats 1300000 in
theorem tested_limit (h : D.Tuning 0 (L j).V A)
    (aw : AdaptedWeight (A.fiber W.zero) w) (y : Y.Integral)
    (ay : AdaptedWeight (Y.fiber W.zero) u)
    (hY : Y.Hidden A (D.mon (L j).V.toArithmeticSystem))
    (supply : ∀ᶠ N in atTop, Offers L N (Ultrafilter.of atTop)) :
    ∀ᶠ N in atTop, Tested L (weightScreen Y y u) N (Ultrafilter.of atTop) := by
  obtain ⟨k,fi,de,⟨p⟩⟩ := limit_present h hY
  have a := tuning_integral h
  have ha := tuning_horizontal h
  have hx := ha.mono p.hf
  filter_upwards [weight_fit a w ha,weight_fit p.integral p.v hx,
    weight_fit y u (hx.epi p.hq),supply] with N fa fx fy sup
  intro Z _ _ α lo hi win τ _ v hv
  obtain ⟨V,hV,r,run⟩ := sup Z win v hv
  refine ⟨V,hV,r,?_⟩
  intro S k' b sch env d G gr bound
  refine ⟨run sch env G gr bound,?_⟩
  obtain ⟨R,hR⟩ := bound
  have cl : MarkedOrbitBranch.Clusters S.U b := by
    rw [sch.ultra]
    exact fun t ht => Filter.Eventually.filter_mono (Ultrafilter.of_le _) (sch.cluster t ht)
  have hl : 0 < lo := lt_of_le_of_lt (le_trans (by norm_num : (0:ℝ) ≤ 7/10) (le_max_left ..)) win.lower
  have hc : 0 < max 1 R := lt_of_lt_of_le one_pos (le_max_left ..)
  exact ⟨_,hc,residue_center L G j h ha a p.integral y aw p.basis ay (orbit_total h aw)
    p.f p.q p.hf p.hq p.wind p.kill fa fx fy sch.scale.tr hc hl env cl
    (fun w => (hR w).trans_le (le_max_right ..)) gr.matches⟩

end AbsoluteHodge.Bridge.Disk.LineSource
