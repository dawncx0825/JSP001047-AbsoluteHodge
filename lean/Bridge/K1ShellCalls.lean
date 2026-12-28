module
public import Bridge.K1HaarTest
public import Bridge.K1AnnularSlot

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice MeasureTheory
open OAI.Analysis.Harmonic Filter Topology
open scoped OAI.Analysis.Harmonic
attribute [local instance] gate_primed present_slides
variable {F : ThermalInput} {X : Safe F.C.mood} {D : Console F X}
    {b : PairedAnnuli} (v : D.Valid b)

def innerCall (r : Bool) (s : ℝ) (u : Circle) :=
  call (v.phase (fun _ => u) r) (v.phase (fun _ => u) (!r)) s

theorem inner_stable (h : D.Stable b) (r : Bool) (s : ℝ) (u w : Circle)
    (e : u ^ b.e.val = w ^ b.e.val) : innerCall v r s u = innerCall v r s w := by
  have eq : b.phase u ^ b.e.val = b.phase w ^ b.e.val := by
    simp only [PairedAnnuli.phase,mul_pow,← Circle.coe_pow,e]
  have lim := Slides.tendsto v r (fun _ => u) s
  have same : (fun i => D.bill r i (b.phase u) s) = (fun i => D.bill r i (b.phase w) s) :=
    funext fun i => h i _ (b.phase_mem _) _ (b.phase_mem _) eq r s
  rw [same] at lim
  exact tendsto_nhds_unique lim (Slides.tendsto v r (fun _ => w) s)

def ShellCalls : Prop :=
  ∀ (r : Bool) (s : ℝ), 0 ≤ s → ShellTest b (innerCall v r s)
    (call (v.root r) (v.root (!r)) (b.h * s + (1-b.h) * b.slip D.A))

def inflation (b : PairedAnnuli) := (b.h + 8 * (Real.exp (-b.S) / b.c)) / b.h

lemma inflation_pos (b : PairedAnnuli) : 0 < inflation b :=
  div_pos (add_pos b.h_pos (mul_pos (by norm_num) (div_pos (Real.exp_pos _) b.c_pos))) b.h_pos

theorem shell_calls (h : D.Stable b) (hs : Real.exp (-b.S) / b.c ≤ 1/2)
    (hc : ∀ r, Continuous (fun z => v.phase (fun _ => z) r)) (ht : ShellCalls v) :
    callBound v (ENNReal.ofReal (inflation b) • circleMeasure) := by
  intro r s hs'
  have ct : Continuous (innerCall v r s) := by unfold innerCall; fun_prop
  have hh := haar_test b ct (fun _ => call_nonneg ..) (inner_stable v h r s) hs (ht r s hs')
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inflation_pos b).le,smul_eq_mul,
    ← mul_assoc,inflation,mul_div_cancel₀ _ b.h_pos.ne']
  exact hh

#print axioms inner_stable
#print axioms shell_calls
end AbsoluteHodge.Bridge.K1
