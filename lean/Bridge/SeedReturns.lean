module
public import Bridge.SeedRaw
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.HilbertWindows
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.DiskRecentering
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLiftsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ReturnPoints
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RatioCancellation
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds

/-! Simultaneous fine and coarse prices for all components and all covers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Real Filter OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem returns_of_windows (upper : UpperHeight) (coarse : WindowCoarse) : Returns := by
  intro ι σ _ _ _ idx W g hg H w hw τ _ h K η hη l hl α ha q hq
  obtain ⟨B,hB,hr⟩ := ReturnCostBounds.of_prerequisites upper Ratio.of_prerequisites
    ι σ idx W g hg H w hw τ h
  obtain ⟨M,_,r,hr',hp⟩ := coarse σ
  have packets := PacketBridge.holds _ _ _ _ _ hp
  obtain ⟨d,hd⟩ := Costs.of_prerequisites σ ι idx
  let p (n : ℕ) := max 2 (q n)
  let b (n : ℕ) := B * p n ^ d * p n
  let A (n : ℕ) := M + log 2 + (Fintype.card σ + 1 : ℝ) * q n
  have ps : K.Little p := (K.little_const (2 : ℝ)).max hq
  have bs : K.Little b := ((K.little_const B).mul (ps.pow d)).mul ps
  have As : K.Little A := (K.little_const (M + log 2)).add
    ((K.little_const (Fintype.card σ + 1 : ℝ)).mul hq)
  have hl' := (sub_pos.mpr hη.2).trans hl.1
  obtain ⟨k,ht⟩ := scale_decimation K l ⟨hl',hl.2⟩
  refine ⟨fun n => max (b n * A n) (b n * r⁻¹),
    (bs.mul As).max (bs.mul (K.little_const _)),?_⟩
  filter_upwards [price_eventually ht hl' hη.2 ha.1 bs] with n hn
  intro e he Z Y f u j base cor deg D onD
  have hq' : q n ≤ p n := le_max_right _ _
  have hp' : 2 ≤ p n := le_max_left _ _
  have h1 : 1 ≤ p n := by linarith
  have off := hr (p n ^ d) (p n) (one_le_pow₀ h1) h1 e
    (hd _ hp' e (he.weaken hq')) Z Y f u j base cor (deg.trans hq') D onD
  constructor
  · rintro ⟨ρ,hρ,hpres⟩ T _ _ _ _ _
    obtain ⟨c,hc,raw⟩ := off _ _ (by linarith [hρ.1]) hpres T
    refine ⟨c,hc,?_⟩
    rw [← ht.eq n]
    have bp : 0 ≤ b n := by unfold b; have := zero_le_one.trans h1; positivity
    exact hn ρ _ _ _ hρ.1 bp c.pos raw
  · intro gaussian T _ _ _ _ _
    obtain ⟨c,hc,raw⟩ := off _ r hr' (gaussian.prescribed D.pos packets) T
    exact ⟨c,hc,raw.height.trans (le_max_left _ _),raw.mass.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))⟩

end AbsoluteHodge.Bridge

