module
public import Bridge.SeedBranch
public import Bridge.SeedHall
public import Bridge.SeedGround
public import Bridge.SeedHallMap

/-! The analytic sheet lands in a geometric component mapping to the
given affine model. The map need not send the new center to the old one. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems SeedRetention
variable {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {W : Hall} {g : ι → W.A}

theorem hall_branch (hg : Generates W g) {K : Stage} {κ : ℝ} {e : ℕ → Equations idx}
    (h : Seed K (W.a ∘ g) κ e) :
    ∃ q err : ℕ → ℝ, K.Little q ∧ K.Faint err ∧
      ∀ᶠ n in atTop, (e n).Costs (q n) ∧
        ∃ (Z : Hall) (u : Hom Z W) (D : Disk Z σ),
          BaseComponent g (e n) u ∧ (Module.finrank ℚ Z.E : ℝ) ≤ q n ∧
          D.center = W.a ∘ g ∘ idx ∧ D.r = Real.exp (-(K.k n)) ∧
          D.On (u.ψ ∘ g ∘ idx) ∧ ContinuousOn D.pt D.ball ∧
          ∀ z ∈ D.ball, ‖u.pt (D.pt z) ∘ g - W.a ∘ g‖ ≤ err n := by
  obtain ⟨L,hL,hI,hfin⟩ := ground W.E
  obtain ⟨q,err,hq,he,hb⟩ := algebraic_branch σ ι idx K _ κ e h L
  refine ⟨q,err,hq,he,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨hc,S,hr,hd,⟨b⟩⟩ := hn
  have hi : Complex.I ∈ S.E := hr.choose hI
  let y := b.point (W.a ∘ g ∘ idx)
  obtain ⟨hle,f,hf,hcomm⟩ := map_of_respects hg S (respects_down S hL hr)
  obtain ⟨u,hu,hm⟩ := hall_component (g := g) S y hi hle f hf hcomm
  have hf' : u.ψ ∘ g = S.Z.b := by rw [hu];exact hf
  exact ⟨hc,_,u,skinDisk S y b,hm,hd,rfl,rfl,skinDisk_on S y b u hf',
    skinDisk_continuous S y b,skinDisk_close S y b u hf'⟩

end AbsoluteHodge.Bridge
