module
public import Bridge.SeedIdentity
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Sheets

/-! The coarse sheet supplies the slow-cost input for the very same
arithmetic image as the fine sheet. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems PeriodBounds.ArithmeticOrbits
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}

def coarse_slip (p : Pair W σ) : Slip W where
  Z := p.Z
  pass := p.pass
  σ := σ
  port := p.link.coarse

theorem slow_coarse (h : Trail c k γ α) :
    SlowCostSequence (fun n => coarse_slip (c n).toPair) k.k := by
  obtain ⟨r,hr,ho⟩ := original_returns h
  exact ⟨k.grows,fun V hv => (h.closing V hv).mono fun _ hn => hn.coarse,
    ι,inferInstance,g,h.gen,r,hr,ho.mono fun _ hn => hn.2⟩

theorem slow_lift {H : Hall} {p : ℕ → Pair H σ} (h : Trail c k γ α)
    (w : Widen H W) (hp : Pair.Closing p) {D : ℕ}
    (hd : ∀ᶠ n in atTop, (p n).LiftOf w (c n).toPair ∧
      (p n).degree ≤ D * (c n).degree)
    {τ : Type} [Fintype τ] {f : τ → H.A} (hf : Generates H f) :
    SlowCostSequence (fun n => coarse_slip (p n)) k.k ∧
      ∀ᶠ n in atTop, (p n).link.fine.Offers (p n).pass f (FineCost (k.k n) α) := by
  obtain ⟨q,hq,hc⟩ := h.cheap
  obtain ⟨r,hr,ho⟩ := h.offers w f _ ((k.little_const (D:ℝ)).mul hq)
  have ht := (hd.and ho).mono fun n hn => hn.2 (p n) hn.1.1 (by
    refine (Nat.cast_le.mpr hn.1.2).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hc n).1.field (Nat.cast_nonneg _))
  exact ⟨⟨k.grows,fun V hv => (hp V hv).mono fun _ hn => hn.coarse,
    τ,inferInstance,f,hf,r,hr,ht.mono fun _ hn => hn.2⟩,ht.mono fun _ hn => hn.1⟩

end AbsoluteHodge.Bridge

