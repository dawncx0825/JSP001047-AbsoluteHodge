module
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Bridge.K1ShellMean
public import OAI.Analysis.Harmonic.CircleMeasure
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
open OAI.Analysis.Harmonic InnerProductSpace Set Metric Real Filter
open scoped Topology
variable {δ : ℝ} {z w : ℂ}

open MeasureTheory
open scoped OAI.Analysis.Harmonic
variable (b : PairedAnnuli)

def deckAngle (u : Circle) : Circle := (u ^ b.e.val)⁻¹

lemma deck_onto : Function.Surjective (deckAngle b) := by
  intro u
  obtain ⟨s,hs⟩ := Circle.exp_surjective u⁻¹
  refine ⟨Circle.exp (s / b.e.val),?_⟩
  rw [deckAngle,← Circle.exp_natCast_mul,mul_div_cancel₀ _ (by exact_mod_cast b.e_pos.ne'),hs,inv_inv]

lemma mirror_phase (u : Circle) : mirror b (b.phase u) = ↑(deckAngle b u) := by
  have hn : (b.low : ℂ) ^ b.e.val ≠ 0 := pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr b.low_pos.ne')
  rw [mirror, PairedAnnuli.phase,← b.low_pow,Complex.ofReal_pow,mul_pow,
    deckAngle,Circle.coe_inv,Circle.coe_pow]
  rw [div_mul_eq_div_div,div_self hn,one_div]

theorem deck_measure : circleMeasure.map (deckAngle b) = circleMeasure := by
  have cm : Continuous (deckAngle b) := by unfold deckAngle; fun_prop
  let m := circleMeasure.map (deckAngle b)
  have pm : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff cm.measurable.aemeasurable).mpr inferInstance
  have lm : m.IsMulLeftInvariant := by
    constructor
    intro z
    obtain ⟨x,rfl⟩ := deck_onto b z
    change (circleMeasure.map (deckAngle b)).map _ = _
    rw [Measure.map_map (by fun_prop) cm.measurable]
    have e : (fun y => deckAngle b x * y) ∘ deckAngle b = deckAngle b ∘ (x * ·) := by
      ext1 y
      simp [deckAngle,mul_pow,mul_comm]
    rw [e,← Measure.map_map cm.measurable (by fun_prop),
      (measurePreserving_mul_left circleMeasure x).map_eq]
  have hm : m.IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure m circleMeasure

theorem deck_average {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    circleAverage f 0 1 = ∫ u : Circle, f (mirror b (b.phase u)) ∂circleMeasure := by
  have hc : Continuous (fun u : Circle => f ↑u) :=
    hf.comp_continuous continuous_subtype_val (fun u => u.property)
  have cm : Continuous (deckAngle b) := by unfold deckAngle; fun_prop
  rw [avg_eq_integral_one]
  simp_rw [mirror_phase]
  exact ((integral_map cm.measurable.aemeasurable hc.aestronglyMeasurable).symm.trans
    (by rw [deck_measure])).symm
#print axioms deck_average
end AbsoluteHodge.Bridge.K1
