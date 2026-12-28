module
public import Bridge.ScreenPPHalfPlane
public import Bridge.ScreenPPLength
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedOrbitGrowth

/-! The nilpotent orbit gives a power bound along the vertical ray. Reverse the metric comparison using Cauchy–Schwarz and the Weil involution. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds SchwarzBounds
open Matrix Filter Topology MumfordTate.Spec IteratedPeriods IteratedPeriods.Monodromy Asymptotics
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {B : Pairing I}
    {F G : Filtration I}

lemma reverse_length (a : B.Positive F) (b : B.Positive G)
    (h : ∀ x, B.lengthSq G x ≤ 2 * B.lengthSq F x) (v : I → ℂ) :
    B.lengthSq F v ≤ 2 * B.lengthSq G v := by
  have hs := norm_polarization_sq_le b v (B.C F *ᵥ v)
  rw [mulVec_mulVec] at hs
  change B.lengthSq F v ^ 2 ≤ _ at hs
  have hc := h (B.C F *ᵥ v)
  have hq : B.lengthSq F (B.C F *ᵥ v) = B.lengthSq F v := by
    rw [Pairing.lengthSq,adjoint_dot,mulVec_mulVec,mulVec_mulVec,mul_assoc,Pairing.H,mul_assoc,a.C_sq,mul_one,a.C_self]
    rfl
  rw [hq] at hc
  have h₀ : 0 ≤ B.lengthSq G v := norm_nonneg _
  have h₁ : 0 ≤ B.lengthSq F v := norm_nonneg _
  nlinarith [hs.trans (mul_le_mul_of_nonneg_left hc h₀)]

variable {T : Mat I} {r : ℝ} {f : ℂ → Fil I} {M : Groups.MHS I}

lemma flag_limit (h : IsPolarizedPeriodDisk B 0 T r f) (L : Limit 0 T f M) :
    limitFlag T f = M.F :=
  ConvergesByGauges.unique h.hasUntwistedLimit (L.extend.convergesByGauges one_pos)

lemma fixed_length (h : IsPolarizedPeriodDisk B 0 T r f) (L : Limit 0 T f M)
    {a : ℤ} {v : I → ℂ} (hv : v ∈ M.W a) :
    (fun y : ℝ => B.lengthSq (f (Complex.I * y)) v) =O[atTop] (fun y => y ^ (a : ℝ)) := by
  obtain ⟨C,c⟩ := exists_uniformPeriodBound B 0 h.quasiUnipotent
  have m : IsUnipotentCover T 1 := ⟨one_pos,by rw [pow_one]; exact L.unip⟩
  have u : ∀ᶠ y : ℝ in atTop, r + C < (Complex.I * y).im := by simpa using eventually_gt_atTop (r+C)
  have p : PolarizedOrbit B (logarithm T) (limitFlag T f) := by
    refine ⟨logarithm_nil _,h.isSkew_logarithm,(h.extend_limitFlag m).1,?_⟩
    filter_upwards [u] with y hy
    exact (c.orbit_bounds h _ hy).1
  rw [L.weight,sub_zero] at hv
  have orb := (p.mem_monodromyWeight_iff_isBigO a v).mp hv
  refine IsBigO.trans (isBigO_iff.mpr ⟨2,?_⟩) orb
  filter_upwards [u,eventually_gt_atTop r] with y hy hr
  obtain ⟨pos,comp⟩ := c.orbit_bounds h _ hy
  rw [Real.norm_of_nonneg (show 0 ≤ B.lengthSq _ v from norm_nonneg _)]
  exact reverse_length (h.pure _ (by simpa using hr)).1 pos comp v

end AbsoluteHodge.Bridge.PP
