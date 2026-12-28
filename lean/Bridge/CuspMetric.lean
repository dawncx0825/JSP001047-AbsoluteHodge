module
public import Bridge.CuspGauge
public import Bridge.ScreenPPRay
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedOrbitGrowth

/-!
Draft, untested. The two analytic hypotheses are estimates on the smooth
fibres, with no hypothesis on the limiting Hodge structures. Adapted from
OpenAI/math, IteratedPeriods/PeriodDiskLimitProof.lean:71–116, and
Bridge/ScreenPPRay.lean. No import of Proofs.PeriodComparison.
-/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix Filter Topology Asymptotics
open OAI.NumberTheory.Transcendence Groups PeriodBounds SchwarzBounds
open IteratedPeriods IteratedPeriods.Monodromy MumfordTate.Spec
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : MHS I} {L : MHS J} {T : Mat J} {f : ℂ → Filtration J}
    {B : Pairing J} {D : Matrix J I ℂ} {r : ℝ}

def MetricWeights (M : MHS I) (B : Pairing J) (f : ℂ → Filtration J)
    (D : Matrix J I ℂ) : Prop :=
  ∀ a : ℤ, a < 0 → ∀ v ∈ M.W a,
    (fun y : ℝ => B.lengthSq (f (Complex.I * y)) (D *ᵥ v)) =O[atTop] fun y => y ^ (a : ℝ)

def MetricFlags (M : MHS I) (B : Pairing J) (f : ℂ → Filtration J)
    (D : Matrix J I ℂ) : Prop :=
  ∀ a : ℤ, ∀ v ∈ M.F a, ∀ b : ℤ, ∀ᶠ y : ℝ in atTop,
    ∃ u ∈ f (Complex.I * y) a, B.lengthSq (f (Complex.I * y)) (D *ᵥ v - u) ≤ 2 * y ^ b

theorem negative_of_metric (h : IsPolarizedPeriodDisk B 0 T r f)
    (lim : SchwarzBounds.Limit 0 T f L) (fix : T * D = D)
    (hW : MetricWeights M B f D) : NegativeLifts M T D := by
  obtain ⟨C,c⟩ := exists_uniformPeriodBound B 0 h.quasiUnipotent
  have m : IsUnipotentCover T 1 := ⟨one_pos,by rw [pow_one]; exact lim.unip⟩
  have u : ∀ᶠ y : ℝ in atTop, r + C < (Complex.I * y).im := by simpa using eventually_gt_atTop (r+C)
  have p : PolarizedOrbit B (logarithm T) (limitFlag T f) := by
    refine ⟨logarithm_nil _,h.isSkew_logarithm,(h.extend_limitFlag m).1,?_⟩
    filter_upwards [u] with y hy
    exact (c.orbit_bounds h _ hy).1
  intro a ha v hv
  apply (invariant_step lim fix v a).mp _ ha
  rw [lim.weight,sub_zero]
  refine (p.mem_monodromyWeight_iff_isBigO a _).mpr
    (IsBigO.trans (isBigO_iff.mpr ⟨2,?_⟩) (hW a ha v hv))
  filter_upwards [u] with y hy
  rw [Real.norm_of_nonneg (show 0 ≤ B.lengthSq _ _ from norm_nonneg _)]
  exact (c.orbit_bounds h _ hy).2 _

theorem approaches_of_metric (h : IsPolarizedPeriodDisk B 0 T r f)
    (lim : SchwarzBounds.Limit 0 T f L) (fix : T * D = D)
    (hF : MetricFlags M B f D) :
    Approaches M T f D (fun n : ℕ => Complex.I * (n : ℝ)) := by
  have hp : ∀ᶠ y : ℝ in atTop, B.Positive (f (Complex.I * y)) := by
    filter_upwards [eventually_gt_atTop r] with y hy
    exact (h.pure _ (by simpa using hy)).1
  obtain ⟨j,top⟩ := L.opposed.topW
  have grow (v : J → ℂ) :
      (fun y : ℝ => B.lengthSq (f (Complex.I * y)) v) =O[atTop] fun y => y ^ j := by
    simpa only [Real.rpow_intCast] using
      PP.fixed_length h lim (a := j) (v := v) (top.ge Submodule.mem_top)
  obtain ⟨d,hd⟩ := exists_decay_rate_for_exp hp grow
    (N := (-Complex.I) • logarithm T) ((logarithm_nil _).smul _)
  have nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  intro a v hv
  obtain ⟨u,hu⟩ := Eventually.choice (hF a v hv d)
  let w (y : ℝ) := NormedSpace.exp (-(Complex.I * y) • logarithm T) *ᵥ u y
  refine ⟨fun n => w (n : ℝ),?_,?_⟩
  · have t := hd (fun y => D *ᵥ v - u y) (hu.mono (fun _ e => e.2))
    have eq (y : ℝ) : (y : ℂ) • ((-Complex.I) • logarithm T) =
        -(Complex.I * y) • logarithm T := by rw [smul_smul]; congr 1; ring
    simp only [eq,mulVec_sub,exp_smul_logarithm_mulVec_of_mul_eq h.quasiUnipotent fix] at t
    have t' : Tendsto w atTop (𝓝 (D *ᵥ v)) := by
      simpa [w] using t.const_sub (D *ᵥ v)
    exact t'.comp nat
  · filter_upwards [nat.eventually hu] with n hn
    exact mulVec_mem_push _ hn.1

#print axioms negative_of_metric
#print axioms approaches_of_metric
end AbsoluteHodge.Bridge.Disk.Shore
