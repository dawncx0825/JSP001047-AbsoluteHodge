module
public import Bridge.OrbitTranslated
public import Bridge.OrbitAssemble

/-! The two inequalities are incompatible on a higher rank quotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.SchwarzBounds PeriodBounds.FlagInterpolation
open PeriodBounds.ArithmeticOrbits
attribute [local instance] binary

theorem impossible [Arena.Facts] : ImpossiblePackets := by
  intro W σ ι _ _ g idx c k γ α ε n _ _ q _ B G π L S K N φ b e A X η lo hi U r
    h hu hg h1 hn ha hx hw hF hG mf mg trail hφ he rows P pack hq hε hη sch ans
  let R := |horizon N 0|
  have hr : horizon N 0 ≤ R := le_abs_self _
  have hl := neg_le_neg hr
  have tr := sch.scale.tr
  have box := tr.macro_box (show -R ≤ R from neg_le_self (abs_nonneg _))
  let H := Region.macro K (-R) R
  letI : S.Brief H := box.narrow_word
  obtain ⟨cuts⟩ := digitCuts tr box hε
  obtain ⟨a,ok⟩ := ans (slotTest cuts (fun j => (P j).T))
    (slotTest_measure cuts (fun j => (P j).T) box)
  have lower := h.lower_home hu hg (a.tint none) hn ha box hl hr hx hw hF hG mf mg
    trail hφ he rows P pack (a.pick none)
  have upper := upper_home cuts P pack hu hg h1 hn ha box hl hr hx hw hF hG mf mg
    trail hφ he a ok
  have hpos : 0 < (a.tint none).L.ηs := hη.trans_le (ok.approved none)
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  exact (not_lt_of_ge (lower.trans upper)) (lt_add_of_pos_right _
    (mul_pos (mul_pos two_pos hpos) (sub_pos.mpr hq')))

end AbsoluteHodge.Bridge.OrbitFrame
