module
public import Bridge.PolarVariation
public import Bridge.OrbitRealCycle
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Unique J] {p : ℕ} [Fact p.Prime] {V : HodgeSystem p W I} {U : HodgeSystem p W J}

omit [DecidableEq J] in
private theorem full_line {S : Submodule ℂ (J → ℂ)} (h : S ≠ ⊥) : S = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [Module.finrank_pi,Fintype.card_unique]
  exact Submodule.one_le_finrank_iff.mpr h

theorem line_zero (h : V.IntegralVariation 0) (f : V.Map U) (hf : f.β ≠ 0) (x : W.Mark) :
    (U.fiber x).W 0 = ⊤ ∧ (U.fiber x).F 0 = ⊤ := by
  obtain ⟨B,hB⟩ := h.polar
  have hr : (f.β.map (algebraMap ℚ ℂ)).mulVecLin.range = ⊤ := by
    apply full_line
    intro e
    apply hf
    have he := LinearMap.range_eq_bot.mp e
    ext i j
    have a := congrFun (LinearMap.congr_fun he (Pi.single j 1)) i
    simpa [mulVec,dotProduct,Pi.single_apply] using a
  have wt (k : ℤ) : (U.fiber x).W k = if 0 ≤ k then ⊤ else ⊥ := by
    have eq := (f.morph x).strictW k
    rw [hr,top_inf_eq,hB.weight] at eq
    rw [← eq]
    split
    · rw [Submodule.map_top,hr]
    · rw [Submodule.map_bot]
  have t : (U.fiber x).W 0 = ⊤ := by simp [wt]
  refine ⟨t,full_line ?_⟩
  intro e
  have s := (U.fiber x).opposed.spanning 0 0 1 (by decide)
  have e' : (U.fiber x).F 1 = ⊥ := bot_unique
    (((U.fiber x).opposed.antiF (show (0:ℤ) ≤ 1 by decide)).trans e.le)
  simp [wt,e,e'] at s

end AbsoluteHodge.Bridge.Disk
