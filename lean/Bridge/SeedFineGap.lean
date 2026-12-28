module
public import Bridge.SeedRetimed
public import Bridge.SeedDisk
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.GapTransfer

/-! Transfer both uniform lower bounds to the final integer scales. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Real MvPolynomial OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem low_mono {ι : Type} {P : MvPolynomial ι ℂ} {u v : ℝ}
    (h : LowPoly u P) (hu : u ≤ v) : LowPoly v P := by
  obtain ⟨hd,E,hE,he,hm,hc⟩ := h
  exact ⟨hd.trans hu,E,hE,he.trans hu,hm,fun i => (hc i).trans hu⟩

theorem fine_gap : FineGap := by
  intro σ _ a κ hκ l hl γ hγ ι _ idx K k ht q hq
  have hl0 : 0 < l := (sub_pos.mpr hκ.2).trans hl.1
  have hg0 : 0 < γ := (div_pos (sub_pos.mpr hκ.2) hl0).trans hγ.1
  have hb : γ*l ∈ Set.Ioo (1 - κ) 1 :=
    ⟨(div_lt_iff₀ hl0).mp hγ.1,((mul_lt_mul_of_pos_right hγ.2 hl0).trans (by simpa using hl.2))⟩
  obtain ⟨δ,hδ,hu⟩ := Gaps.of_prerequisites.1 σ a κ hκ _ hb ι idx
  filter_upwards [(ht.stable q).mp hq δ hδ,K.grows.eventually hu] with n hn hv
  intro hsep
  obtain ⟨hr,hw⟩ := hv hsep
  have hq' : q n ≤ K.k n ^ δ := (le_abs_self _).trans hn
  have he : exp (-(k.k n ^ γ)) ≤ exp (-(K.k n ^ (γ*l))) := by
    apply exp_le_exp.mpr
    apply neg_le_neg
    rw [mul_comm γ, rpow_mul (K.pos n).le,ht.eq]
    exact rpow_le_rpow (rpow_nonneg (K.pos n).le _) (Nat.le_ceil _) hg0.le
  constructor
  · intro P hp hne A hA t hnz ht'
    exact he.trans (hr P (low_mono hp hq') hne A hA t hnz ht')
  · intro e he' A hA b hsol P hp hne
    exact he.trans (hw e (SeedRetention.enlarge hq' he') A hA b hsol P (low_mono hp hq') hne)

end AbsoluteHodge.Bridge
