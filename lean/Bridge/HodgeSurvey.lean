module
public import Bridge.HodgeEar
import Bridge.K1Inputs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Filter Disk Disk.LineSource OrbitFrame Isolate OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology

attribute [local instance] binary FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
  K1.flag_optics K1.array_recovery
variable {W : Hall} {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (L : J → LineSource W) (X : Screen W (Option I))

local notation "labels" => Option (Fin 1)
local notation "u₀" => Ultrafilter.of (atTop : Filter ℕ)

/-- Only scheduled charts on actual punctured lines, with fixed label
type, precision and height exponent. -/
def SurveyAt (Z : Type) [Finite Z] [Nonempty Z] (N : ℕ) (α : ℝ) : Prop :=
  ∀ {τ : Type} [Fintype τ] (v : τ → W.A), Algebra.adjoin W.E (Set.range v) = ⊤ →
    ∃ U ∈ 𝓝 W.zero, ∃ r,
    ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch W Z},
    Scheduled u₀ v α U r S k b →
    ∀ env : KEnv k (packetHours (blocks L) (family L) b) (charts L) N α,
      Framed k Therm.front α (seesEar (k := k) (U := u₀)
        (a := packetHours (blocks L) (family L) b) env.big Therm.front (charts L))

theorem survey_of_specialization (sp : HodgeBounds.Specialization)
    (Z : Type) [Finite Z] [Nonempty Z] (N : ℕ) (α : ℝ) :
    SurveyAt L Z N α := by
  intro τ _ v hv
  refine ⟨Set.univ,Filter.univ_mem,0,?_⟩
  intro S k b _ env κ _ c valid
  let : T2Space (chapel (blocks L)).T := mark_hausdorff W
  exact (sp (.inl rfl) u₀ (Ultrafilter.of_le _) Therm.front
    (sub_pos.mpr Therm.front_lt) k _ (charts L) N α env).2 c valid

variable {n : Type} [Fintype n] [DecidableEq n]

def CenterReady (Y : Screen W n) (N : ℕ) : Prop :=
  ∀ (Z : Type) [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → W.A) {U : Set W.Mark} {r : ℝ}
      {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch W Z},
    Scheduled u₀ v α U r S k b →
    ∀ env : KEnv k (packetHours (blocks L) (family L) b) (charts L) N α,
    let d := packetHours (blocks L) (family L) b
    ∀ (G : Choices d u₀ → ∀ z, ChartGrid d k N z)
      (_gr : Grids (Ultrafilter.of_le _) env.big G),
      (∃ R : ℝ, ∀ w : World (ChartGrid.devices (charts L) G hi) lo, w.tint.c < R) →
      ∃ C : ℝ, 0 < C ∧
        AtCenter (ChartGrid.devices (charts L) G hi) lo C (fun _ p => Y.score S b p)

variable (j : J) {D : (L j).C.TangentialMarking}
    {A : HodgeSystem 2 W (L j).I} {w : (L j).I → ℤ} {u : n → ℤ}
    {Y : HodgeSystem 2 W n}
set_option maxHeartbeats 1700000 in
theorem center_ready [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]
    (h : D.Tuning 0 (L j).V A)
    (aw : AdaptedWeight (A.fiber W.zero) w) (y : Y.Integral)
    (ay : AdaptedWeight (Y.fiber W.zero) u)
    (hY : Y.Hidden A (D.mon (L j).V.toArithmeticSystem)) :
    ∀ᶠ N in atTop, CenterReady L (weightScreen Y y u) N := by
  obtain ⟨k,fi,de,⟨p⟩⟩ := limit_present h hY
  have a := tuning_integral h
  have ha := tuning_horizontal h
  have hx := ha.mono p.hf
  filter_upwards [weight_fit a w ha,weight_fit p.integral p.v hx,
    weight_fit y u (hx.epi p.hq)] with N fa fx fy
  intro Z _ _ α lo hi win τ _ v V r S k2 b sch env d G gr bound
  obtain ⟨R,hR⟩ := bound
  have cl : MarkedOrbitBranch.Clusters S.U b := by
    rw [sch.ultra]
    exact fun t ht => Filter.Eventually.filter_mono (Ultrafilter.of_le _) (sch.cluster t ht)
  have hl : 0 < lo := lt_of_le_of_lt (le_trans (by norm_num : (0:ℝ) ≤ 7/10) (le_max_left ..)) win.lower
  have hc : 0 < max 1 R := lt_of_lt_of_le one_pos (le_max_left ..)
  exact ⟨_,hc,residue_center L G j h ha a p.integral y aw p.basis ay (orbit_total h aw)
    p.f p.q p.hf p.hq p.wind p.kill fa fx fy sch.scale.tr hc hl env cl
    (fun w => (hR w).trans_le (le_max_right ..)) gr.matches⟩
#print axioms center_ready
#print axioms survey_of_specialization
end AbsoluteHodge.Bridge.RankTest
