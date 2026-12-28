module
public import Bridge.SeedDisk
public import Bridge.SeedIdeal
public import Bridge.SeedSelection

/-! Fine sheets lie on the original algebraic locus. All polynomial
relations and all points of each sheet share one starting index. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter MvPolynomial OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
variable {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {x : ι → ℂ}

def specializes (x y : ι → ℂ) : Prop :=
  ∀ P : MvPolynomial ι (algebraicClosure ℚ ℂ), aeval x P = 0 → aeval y P = 0

omit [Fintype σ] in
theorem selected {E : Equations idx} {A : σ → ℂ} {y : ι → ℂ} (h : E.Solves A y) :
    y ∘ idx = A := by
  funext j
  have hv := h.value (idx j)
  simpa [Equations.value,E.selected,sub_eq_zero] using hv

def onSheet (x : ι → ℂ) (E : Equations idx) (K err : ℝ) : Prop :=
  ∃ b : (σ → ℂ) → ι → ℂ, AnalyticOnNhd ℂ b (omega (x ∘ idx) K) ∧
    ∀ A ∈ omega (x ∘ idx) K, E.Solves A (b A) ∧ ‖b A - x‖ ≤ err ∧
      b A ∘ idx = A ∧ specializes x (b A)

theorem sheet (g : GapsAt ℂ) (arch : CoordsArch) {s : Stage}
    {e : ℕ → Equations idx} {κ : ℝ} (h : Seed s x κ e) :
    ∃ err, s.Faint err ∧ ∀ᶠ n in atTop, onSheet x (e n) (s.k n) (err n) := by
  obtain ⟨err,he,ha⟩ := arch σ ι idx s x κ e h
  have hz : ∀ᶠ n in atTop, ∀ y ∈ nearby x s e err n, specializes x y := by
    apply SeedIdeal.all_relations
    intro P hp
    let c := algebraMap (algebraicClosure ℚ ℂ) ℂ
    have hP : eval x (MvPolynomial.map c P) = 0 := by rw [eval_map]; exact hp
    filter_upwards [retain g h he _ (SeedIdeal.eventually_low P) hP] with n hn
    intro y hy
    have hu := hn y hy
    rw [eval_map] at hu
    exact hu
  refine ⟨err,he,?_⟩
  filter_upwards [ha,hz] with n hn hu
  obtain ⟨b,hb,hs⟩ := hn
  refine ⟨b,hb,fun A hA => ?_⟩
  obtain ⟨hsol,hclose⟩ := hs A hA
  exact ⟨hsol,hclose,selected hsol,hu (b A) ⟨hclose,A,hA,hsol⟩⟩

end AbsoluteHodge.Bridge.SeedRetention
