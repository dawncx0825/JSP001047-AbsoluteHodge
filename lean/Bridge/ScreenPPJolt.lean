module
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformVisibility

/-! Extract the quantitative shear bound for a controlled real seed.
The coefficient is uniform in the measurement data and the temperature. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open CuspComparison StateSpace Filter _root_.Topology

variable [Digit] [Arena.Facts] [StateLaws] [StepMotion] [ShearOne]
    {ι : Type} {A : ι → Arena} [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold]
    {l : Filter ι} {k : ι → ℝ} {m : ∀ i, Meter (A i)} {t : Therm} {b : ℝ}

-- Specialize the quantitative estimate used in CuspComparison.Bright.tingling.
theorem jolt_bound (h : AsymptoticMeasurements l k m)
    {v} (seed : ControlledSeed l k m t reQ v) (ht : 0 < t.width) (hb : 0 ≤ b) (hlt : b < 1) :
    ∀ᶠ i in l, ∀ z : ℝ, 0 < z → z ≤ 1 → Real.log (1 / z) ≤ 1 * (k i) ^ b →
      t.width * √((1-b)/4) / 8 * √(Real.log (k i)) ≤ jolt (glow t (v i)) z := by
  have bright := ((radiance.applies h t).real seed).1.1
  obtain ⟨C,hC⟩ := bright.quiet 2
  obtain ⟨_,D,hD⟩ := marker_bounds t.width
  let E := 2 * (2*C + Meter.Laws.static t + 8 + 32 * (3 + 1)) + 8*D
  let r := t.width * √((1-b)/4)
  have gap := sub_pos.mpr hlt
  have pos : 0 < r := by unfold r; positivity
  have big := (tendsto_rpow_atTop (half_pos gap)).comp h.grows
  have grows := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp h.grows)).const_mul_atTop pos
  obtain ⟨_,L⟩ := h.laws
  filter_upwards [hC,h.grows.eventually (eventually_ge_atTop 1),
    big.eventually (eventually_ge_atTop ((Digit.val:ℝ)^2)),
    grows.eventually (eventually_ge_atTop (2 * E))] with i hi hk hi' pay
  intro z hz hz' hz''
  have price : r * √(Real.log (k i)) ≤ E + 4 * jolt (glow t (v i)) z :=
    (L i).jolted hb hlt zero_le_one hz hz' hz'' hk hi' hi (hD le_rfl).2.2.2.1
  change 2 * E ≤ r * √(Real.log (k i)) at pay
  change r / 8 * √(Real.log (k i)) ≤ _
  linarith

end AbsoluteHodge.Bridge.PP
