module
public import Bridge.SeedFine
public import Bridge.SeedHallBranch
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.DiskRecentering
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLiftsProofs

/-! Packet estimates at every sufficiently late scale of the same branch. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
variable {ι σ : Type} [Fintype ι] [Fintype σ] [Nonempty σ]
    {idx : σ → ι} {W : Hall} {g : ι → W.A}

theorem FineData.packets (windows : WindowComplex) {x : ι → ℂ}
    {K : Stage} {κ ξ : ℝ} {e : ℕ → Equations idx} {err : ℕ → ℝ}
    (h : FineData x idx K κ ξ e err) {η : ℝ} (hη : η ∈ Set.Ioo (0:ℝ) ξ) :
    ∀ᶠ n in atTop, let U := omega (x ∘ idx) (K.k n)
      Fine U η (K.k n) ∧ ∃ ρ ∈ Set.Ioc (0:ℝ) 1,
        2 < K.k n ^ (1-η) * ρ ∧ Packets U (K.k n ^ (1-η) * ρ) ρ := by
  filter_upwards [h.balls,K.grows.eventually
    (windows σ (x ∘ idx) ξ h.exponent η hη)] with n hn hw
  obtain ⟨ρ,hr,ht,hu⟩ := hw hn
  have hp := PacketBridge.holds _ _ _ _ _ hu
  exact ⟨⟨ρ,hr,hp.prescribed (by linarith [hr.1])⟩,ρ,hr,ht,hp⟩

theorem FineData.component (windows : WindowComplex) (hg : Generates W g)
    {K : Stage} {κ ξ : ℝ} {e : ℕ → Equations idx} {err : ℕ → ℝ}
    (h : FineData (W.a ∘ g) idx K κ ξ e err) {η : ℝ} (hη : η ∈ Set.Ioo (0:ℝ) ξ) :
    ∃ q loss : ℕ → ℝ, K.Little q ∧ K.Faint loss ∧
      ∀ᶠ n in atTop, (e n).Costs (q n) ∧
        ∃ (Z : Hall) (u : Hom Z W) (D : Disk Z σ),
          BaseComponent g (e n) u ∧ (Module.finrank ℚ Z.E : ℝ) ≤ q n ∧
          D.center = W.a ∘ g ∘ idx ∧ D.r = Real.exp (-(K.k n)) ∧
          D.On (u.ψ ∘ g ∘ idx) ∧ ContinuousOn D.pt D.ball ∧
          (∀ z ∈ D.ball, ‖u.pt (D.pt z) ∘ g - W.a ∘ g‖ ≤ loss n) ∧
          Fine D.ball η (K.k n) ∧ ∃ ρ ∈ Set.Ioc (0:ℝ) 1,
            2 < K.k n ^ (1-η) * ρ ∧ Packets D.ball (K.k n ^ (1-η) * ρ) ρ := by
  obtain ⟨q,b,hq,hb,hc⟩ := hall_branch hg h.seed
  refine ⟨q,b,hq,hb,?_⟩
  filter_upwards [hc,h.packets windows hη] with n hn ht
  obtain ⟨he,Z,u,D,hb',hd,hc',hr,ho,ht',hs⟩ := hn
  refine ⟨he,Z,u,D,hb',hd,hc',hr,ho,ht',hs,?_⟩
  have eq : D.ball = omega ((W.a ∘ g) ∘ idx) (K.k n) := by
    unfold Disk.ball
    rw [hc',hr]
    rfl
  rw [eq]
  exact ht

end AbsoluteHodge.Bridge
