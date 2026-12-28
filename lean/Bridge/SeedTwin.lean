module
public import Bridge.SeedWindow
public import Bridge.SeedOffers

/-! The data carried by one pair of unmarked sheets. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
variable {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {W : Hall}

structure TwinStep (g : ι → W.A) (e : Equations idx) (K q err ε : ℝ) where
  Z : Hall
  u : Hom Z W
  t : Twin Z σ
  base : BaseComponent g e u
  field : (Module.finrank ℚ Z.E : ℝ) ≤ q
  bounded : e.Bounded q
  gaussian : Gaussian q t.coarse.center t.coarse.r
  center : t.fine.center = W.a ∘ g ∘ idx
  radius : t.fine.r = Real.exp (-K)
  fine_on : t.fine.On (u.ψ ∘ g ∘ idx)
  coarse_on : t.coarse.On (u.ψ ∘ g ∘ idx)
  near (z) : z ∈ t.fine.ball → ‖u.pt (t.fine.pt z) ∘ g - W.a ∘ g‖ ≤ err
  close (p) : p ∈ t.image → ‖u.pt p ∘ g - W.a ∘ g‖ < ε

end AbsoluteHodge.Bridge

