module
public import Bridge.PolarSource
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Admissibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure

/-! Polarizing the Tate character in all marked fibers and passing
from constant ranks to a uniform bound on Hodge filtrations. -/
@[expose] public noncomputable section
set_option maxHeartbeats 540000
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec MumfordTate.Spec.View
open PeriodBounds.MarkedSystems HodgeSystem

theorem step_still (d : ℤ) :
    ∃ B, Still (MHS.step Unit (-d)).sys (-2*d) B := by
  have m : (line (-d)).HasMHS id (MHS.step Unit (-d)) := by
    rw [line_eq,neg_neg]
    exact tate_line.linePow_hasMHS d
  have e : (MHS.step Unit (-d)).sys = line (-d) :=
    RSys.ext rfl (funext fun t => (m.act t).symm)
  have w : (line (-d)).T weilParam = 1 := by
    apply gl1.injective
    rw [gl1_line,map_one]
    have a : weilParam.1 * weilParam.2 = 1 := by
      apply Units.ext
      change Complex.I * (-Complex.I) = 1
      rw [mul_neg,Complex.I_mul_I,neg_neg]
    rw [a,_root_.one_zpow]
  obtain ⟨B,b⟩ := (RSys.unit_polarizable ⊤ weilParam).lineTwist w
  rw [RSys.unit_lineTwist,RSys.unit_lineTwist,← line_add,show -d + -d = -2*d by ring] at b
  rw [e]
  refine ⟨B,m.isMHS,?_,b⟩
  rw [line_eq,neg_neg]
  exact tate_line.pureWeight.linePow d

variable {H : Hall} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {V : HodgeSystem p H I}

theorem tate_glow (d : ℤ) : ∃ B, (HodgeSystem.tate p H d).Glow (-2*d) B := by
  obtain ⟨B,h⟩ := step_still d
  refine ⟨B,fun x => h,fun x y e => ?_⟩
  change ((1 : Matrix Unit Unit ℚ).map (algebraMap ℚ ℂ)).conjTranspose *
      B * (1 : Matrix Unit Unit ℚ).map (algebraMap ℚ ℂ) = B
  simp

theorem span_of_horizontal (h : V.Horizontal) :
    ∃ L : ℕ, (∀ x, (V.fiber x).F (-L) = ⊤) ∧ ∀ x, (V.fiber x).F (L+1) = ⊥ := by
  obtain ⟨a,ha⟩ := (V.fiber H.zero).opposed.topF
  obtain ⟨b,hb⟩ := (V.fiber H.zero).opposed.botF
  let L := a.natAbs+b.natAbs
  refine ⟨L,fun x => ?_,fun x => ?_⟩
  · have eq : (V.fiber x).F a = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [h.rank_F x H.zero,ha]
      simp
    exact top_unique (eq.ge.trans ((V.fiber x).opposed.antiF (by unfold L;omega)))
  · have eq : (V.fiber x).F b = ⊥ := by
      rw [← Submodule.finrank_eq_zero,h.rank_F x H.zero,hb]
      simp
    exact bot_unique (((V.fiber x).opposed.antiF (by unfold L;omega)).trans eq.le)

end AbsoluteHodge.Bridge.Disk
