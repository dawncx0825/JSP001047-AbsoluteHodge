module
public import Bridge.ScreenPPRate
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
import Mathlib.Analysis.Complex.Schwarz

/-! Every analytic scene in moving coordinates admits a uniformly steady normalized frame after zooming at a positive pitch. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence
open Schanuel.MovingFlags Matrix Filter Topology Metric OAI.Analysis
open PeriodBounds PeriodBounds.FlagInterpolation FlagInterpolation.TransverseCharts
open scoped Matrix.Norms.Frobenius ContDiff

variable {Ω I : Type} [Fintype I] [DecidableEq I]
    {u : Ultrafilter Ω} {K D : LogScale u} {b c : ℝ} {w : I → ℤ} {d : Ω → I → ℝ}

theorem focus {N : ℕ} {F : Ω → ℂ → Tape ℂ I}
    (scene : Scene u N F) (hd : ComparableFrames K w d)
    (pitch : Pitch K b D) (hb : 0 < b) (hc : 0 < c) :
    ∃ p g, InScale N p ∧ Camera u (zoomFlag d (zoom D c) F) p g := by
  classical
  obtain ⟨p,hp,lift⟩ := zoom_lift scene hd pitch hb hc
  obtain ⟨C,r,hr,adapt⟩ := steady_radius p
  let M := (Nat.card I:ℝ) + 1
  have mp : 0 < M := by unfold M; positivity
  let ε := r / (M * M)
  let Y := zoomFlag d (zoom D c) F
  have make : ∀ᶠ i in u, ∃ g B, Steady (Y i) p B g C := by
    filter_upwards [lift ε (by unfold ε; positivity)] with i hi
    obtain ⟨L,_,center,move⟩ := hi
    obtain ⟨U,s,eq,bound⟩ := center.toUnitary
    have a : ‖U‖ ≤ Nat.card I := by simpa using norm_le_card zero_le_one bound
    have sm : ‖U‖ ≤ M := a.trans (le_add_of_nonneg_right zero_le_one)
    have inv : ‖U⁻¹‖ ≤ M := by rw [eq,frobenius_norm_conjTranspose]; exact sm
    let A := fun z => U⁻¹ * (L z * U)
    apply adapt U s.unit eq a A
    intro z hz
    obtain ⟨an,h,ho,v⟩ := move z hz
    refine ⟨analyticAt_const.mul (an.mul analyticAt_const),?_,ho,?_⟩
    · have e : A z - 1 = U⁻¹ * ((L z - 1) * U) := by
        rw [Matrix.sub_mul, one_mul,Matrix.mul_sub,matL s.unit]
      rw [e]
      refine lt_of_le_of_lt ((frobenius_norm_mul ..).trans
        (mul_le_mul inv ((frobenius_norm_mul ..).trans
          (mul_le_mul_of_nonneg_left sm (norm_nonneg _))) (norm_nonneg _) mp.le)) ?_
      rw [mul_comm M,mul_assoc]
      exact (lt_div_iff₀ (mul_pos mp mp)).mp h
    · have e : std (R := ℂ) p = IteratedPeriods.standardFiltration p := by
        ext j v
        exact mem_std
      change push U (push (U⁻¹ * (L z * U)) (IteratedPeriods.standardFiltration p)) = _
      rw [← e,push_mul,push_right s.unit,push_mul,s.eq]
      exact v
  have all (i : Ω) : ∃ g, (∃ g B, Steady (Y i) p B g C) → ∃ B, Steady (Y i) p B g C := by
    by_cases e : ∃ g B, Steady (Y i) p B g C
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    · exact ⟨fun _ => 1,fun h => False.elim (e h)⟩
  choose g hg using all
  exact ⟨p,g,hp,C,make.mono hg⟩

end AbsoluteHodge.Bridge.PP
