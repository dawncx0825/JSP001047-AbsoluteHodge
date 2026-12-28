module
public import Bridge.SeedReturns
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.TwoSheetReturns
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds

/-! Transfer prices to every compatible marked lift. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
variable {ι σ : Type} [Fintype ι] [Fintype σ] {W Y Z : Hall}

theorem port_on {P : Port Y σ} {b : Pass Y Z} {S : Port Z σ}
    (h : P.Over b S) {v : σ → Z.A} (hv : S.surface.On v) :
    P.surface.On (b.ψ ∘ v) := by
  intro z hz
  have hz' : z ∈ S.disk := by unfold Port.disk; rw [← h.1,← h.2.1]; exact hz
  change b.pt (Y.loc (P.mark z)) ∘ v = z
  rw [← b.loc_lift,h.2.2 _ hz]
  exact hv z hz'

theorem port_disk {P : Port Y σ} {b : Pass Y Z} {S : Port Z σ}
    (h : P.Over b S) : P.surface.ball = S.disk := by
  change Metric.ball P.center P.r = Metric.ball S.center S.r
  rw [h.1,h.2.1]

omit [Fintype σ] in
theorem gaussian_up {p q r : ℝ} {a : σ → ℂ} (h : Gaussian p a r) (hp : p ≤ q) :
    Gaussian q a r :=
  ⟨h.center_mem,h.rational,fun i => (h.center_height i).trans hp,h.radius_height.trans hp⟩

variable [Nonempty σ] {g : ι → W.A} {idx : σ → ι}
    {c : ℕ → Couple W g idx} {K k : Stage} {κ η l α : ℝ}
theorem course_offers (ret : Returns) (hc : Course c K κ η) (ht : Retimed K k l)
    (hl : l ∈ Set.Ioo (1-η) 1) (ha : α ∈ Set.Ioo ((1-η)/l) 1)
    {H : Hall} (w : Widen H W) {τ : Type} [Fintype τ] (h : τ → H.A)
    (q : ℕ → ℝ) (hq : k.Little q) :
    ∃ r : ℕ → ℝ, k.Little r ∧
      ∀ᶠ n in atTop, ∀ p : Pair H σ, p.LiftOf w (c n).toPair →
        (p.degree : ℝ) ≤ q n →
        p.link.fine.Offers p.pass h (FineCost (k.k n) α) ∧
        p.link.coarse.Offers p.pass h (CoarseCost (r n)) := by
  obtain ⟨u,hu,hu'⟩ := hc.cheap
  obtain ⟨r,hr,hr'⟩ := ret ι σ idx W g hc.gen H w.toHom w.etale τ h K η hc.η_mem
    l hl α ha _ (hu.max ((ht.stable q).mp hq))
  refine ⟨r,(ht.stable r).mpr hr,?_⟩
  filter_upwards [hr'] with n hn
  rintro p ⟨b,hb⟩ hd
  have hh := hn (c n).e ((hu' n).bounded.weaken (le_max_left ..))
    _ _ _ _ _ (c n).base hb.corner (hd.trans (le_max_right ..))
  constructor
  · rw [ht.eq]
    apply (hh p.link.fine.surface (port_on hb.fine (c n).fine_on)).1
    rw [port_disk hb.fine]
    exact hc.fine n
  · apply (hh p.link.coarse.surface (port_on hb.coarse (c n).coarse_on)).2
    change Gaussian _ p.link.coarse.center p.link.coarse.r
    rw [hb.coarse.1,hb.coarse.2.1]
    exact gaussian_up (hu' n).gaussian (le_max_left ..)

end AbsoluteHodge.Bridge

