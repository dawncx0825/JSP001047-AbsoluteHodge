module
public import Bridge.K1Outputs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Grid
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT
open TensorArrays Filter Topology Matrix
open scoped unitInterval
attribute [local instance] gate_primed
set_option maxHeartbeats 1400000
variable {b : PairedAnnuli} {F : ThermalInput} {X : Safe F.C.mood}

open Real
def slope (a t : ℝ) : ℤ := ⌊a / t⌋

lemma rounded (F : ThermalInput) (a : ℝ) :
    Tendsto (fun i => F.b.t i * (slope a (F.b.t i) : ℝ)) F.b.U (𝓝 a) := by
  have lo : Tendsto (fun i => a - F.b.t i) F.b.U (𝓝 a) := by
    simpa using F.b.t_zero.const_sub a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
  · intro i
    have h := (div_lt_iff₀ (F.b.t_pos i)).mp (Int.lt_floor_add_one (a/F.b.t i))
    unfold slope
    linarith
  · intro i
    change F.b.t i * (slope a (F.b.t i) : ℝ) ≤ a
    rw [mul_comm]
    exact (le_div_iff₀ (F.b.t_pos i)).mp (Int.floor_le _)

/-- The value at zero only makes the matrix globally surjective.
Regularity is needed on the closed annulus. -/
def wave (b : PairedAnnuli) (A B t : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 1 else (exp (A/t) : ℂ) * (z ^ b.e.val) ^ slope B t

lemma wave_ne (b : PairedAnnuli) (A B t : ℝ) (z : ℂ) : wave b A B t z ≠ 0 := by
  unfold wave
  split
  · exact one_ne_zero
  · rename_i hz
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_ne_zero _))
      (zpow_ne_zero _ (pow_ne_zero _ hz))

lemma wave_reg (b : PairedAnnuli) (A B t : ℝ) : Regular b (wave b A B t) := by
  have h (z : ℂ) (hz : z ∈ b.shell) : AnalyticAt ℂ (wave b A B t) z := by
    have e : (fun w : ℂ => (exp (A/t) : ℂ) * (w^b.e.val)^slope B t) =ᶠ[𝓝 z] wave b A B t := by
      filter_upwards [eventually_ne_nhds (b.ne_zero hz)] with w hw
      exact (ite_eq_right hw).symm
    apply AnalyticAt.congr _ e
    exact analyticAt_const.mul ((analyticAt_id.pow _).zpow (pow_ne_zero _ (b.ne_zero hz)))
  exact ⟨fun z hz => (h z hz).continuousAt.continuousWithinAt,
    fun z hz => (h z (interior_subset hz)).differentiableAt.differentiableWithinAt⟩

def tune (b : PairedAnnuli) (u v : ℝ) :=
  wave b (u + v * log b.c' / (b.S + log b.c')) (-v / (b.S + log b.c'))

lemma tune_limit (F : ThermalInput) (u v : ℝ) {z : F.ι → ℂ} (hz : ∀ i, z i ∈ b.shell)
    {d : ℝ} (hd : ∀ i, b.depth (z i) = d) :
    Tendsto (fun i => F.b.t i * log ‖tune b u v (F.b.t i) (z i)‖) F.b.U (𝓝 (u + v*d)) := by
  let m := b.S + log b.c'
  let B := -v / m
  let A := u + v * log b.c' / m
  let L := log b.c' - d*m
  have hm : m ≠ 0 := b.log_margin_pos.ne'
  have eq : A + B*L = u + v*d := by unfold A B L; field_simp; ring
  rw [← eq]
  apply (((rounded F B).mul_const L).const_add A).congr'
  filter_upwards with i
  have ld : log (‖z i‖ ^ b.e.val) = L := by
    have h := (div_eq_iff b.log_margin_pos.ne').mp (hd i)
    unfold L m
    linarith
  change A + F.b.t i * (slope B (F.b.t i) : ℝ) * L =
    F.b.t i * log ‖wave b A B (F.b.t i) (z i)‖
  rw [wave,ite_eq_right (b.ne_zero (hz i)),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),norm_zpow,norm_pow,log_mul (exp_ne_zero _)
    (zpow_ne_zero _ (b.norm_pow_pos (hz i)).ne'),log_exp,log_zpow,ld,mul_add,
    mul_div_cancel₀ _ (F.b.t_pos i).ne',mul_assoc]
#print axioms wave_reg
#print axioms tune_limit
end AbsoluteHodge.Bridge.K1.Grid
