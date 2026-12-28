module
public import Bridge.ScreenPPSequence
public import Bridge.K1Casts
public import Bridge.ScreenPPPressure
public import Bridge.ScreenPPStationary

/-! Test actual arithmetic grids at a common base. Each scale has one fixed
choice of grids before the archimedean cutoff is taken. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open Filter
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology

attribute [local instance] FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
variable [Digit] {W : Hall} {J n : Type} [Fintype J] [DecidableEq J]
  [Fintype n] [DecidableEq n] (L : J → LineSource W) (X : Screen W n)

def Tested (N : ℕ) (f : Ultrafilter ℕ) : Prop :=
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
      CastSupply gr (charts L) hi α ∧
      ∃ C : ℝ, 0 < C ∧
        AtCenter (ChartGrid.devices (charts L) G hi) lo C (fun _ p => X.score S b p)

set_option maxHeartbeats 800000 in
theorem center_of_tested {N : ℕ} {f : Ultrafilter ℕ}
    (bin : Digit.val = 2) (h : Tested L X N f) : CenterTest L X N f := by
  intro Z _ _ α lo hi win τ _ v hv
  obtain ⟨U,hU,r,run⟩ := h Z win v hv
  refine ⟨U,hU,r,?_⟩
  intro S k b sch env
  obtain ⟨G,R,gr,_,bound⟩ := uniform_grids (d := packetHours (blocks L) (family L) b)
    (.inl bin) sch.scale.tr env.big env.size (Ultrafilter.of_le (atTop : Filter ℕ)) (charts L) hi lo
  obtain ⟨pre,C,pos,atc⟩ := run sch env G gr ⟨R,bound⟩
  exact ⟨G,C,pos,pre.measured sch.scale.tr env.plays,atc⟩

end AbsoluteHodge.Bridge.Disk.LineSource
