module
public import Bridge.SeedSheet
public import Bridge.SeedFineGap
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.FineCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.GapTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolydiskBound

/-! Fine sheets through an arbitrary marked tuple, with a common scale
for all algebraic relations and the height and gap estimates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Real OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds SeedRetention
variable {ι σ : Type} [Fintype ι] [Fintype σ]

structure FineData (x : ι → ℂ) (idx : σ → ι) (K : Stage)
    (κ ξ : ℝ) (e : ℕ → Equations idx) (err : ℕ → ℝ) : Prop where
  seed : Seed K x κ e
  dyadic : K.Dyadic
  increasing : StrictMono K.k
  exponent : ξ ∈ Set.Ioo (0:ℝ) 1
  balls : ∀ᶠ n in atTop, BallBound (x ∘ idx) ξ (K.k n)
  cost : ∃ q, K.Little q ∧ ∀ n, (e n).Costs (q n)
  faint : K.Faint err
  surface : ∀ᶠ n in atTop, onSheet x (e n) (K.k n) (err n)

theorem fine_data (x : ι → ℂ) (i : ι) (hi : Transcendental ℚ (x i)) :
    ∃ (m : ℕ) (idx : Fin (m+1) → ι), idx 0 = i ∧
      ∃ K κ ξ e err, FineData x idx K κ ξ e err := by
  obtain ⟨m,idx,hi0,K,hd,hm,κ,e,h⟩ := selection_complex ι x i hi
  obtain ⟨err,he,hb⟩ := sheet Gaps.of_prerequisites.1 CoordsArch.of_prerequisites h
  obtain ⟨ξ,hξ,hx⟩ := Balls.of_prerequisites.1 _ (x ∘ idx) κ h.mem
  exact ⟨m,idx,hi0,K,κ,ξ,e,err,h,hd,hm,hξ,
    (K.grows.eventually hx).mono fun n hn => hn (h.sep n),
    cheap Costs.of_prerequisites h,he,hb⟩

theorem FineData.retime {x : ι → ℂ} {idx : σ → ι} {K : Stage}
    {κ ξ : ℝ} {e : ℕ → Equations idx} {err : ℕ → ℝ}
    (h : FineData x idx K κ ξ e err)
    (l : ℝ) (hl : l ∈ Set.Ioo (1 - κ) 1)
    (γ : ℝ) (hγ : γ ∈ Set.Ioo ((1 - κ)/l) 1) :
    ∃ k : Stage, Retimed K k l ∧
      (∃ q, k.Little q ∧ ∀ n, (e n).Costs (q n)) ∧
      (∀ C : ℝ, ∀ᶠ n in atTop, ‖err n‖ ≤ exp (-(C * k.k n))) ∧
      ∀ q : ℕ → ℝ, k.Little q → ∀ᶠ n in atTop,
        RootGap (x ∘ idx) (K.k n) (q n) (exp (-(k.k n ^ γ))) ∧
        ValueGap idx (x ∘ idx) (K.k n) (q n) (exp (-(k.k n ^ γ))) := by
  obtain ⟨k,ht⟩ := scale_decimation K l ⟨(sub_pos.mpr h.seed.mem.2).trans hl.1,hl.2⟩
  obtain ⟨q,hq,hc⟩ := h.cost
  refine ⟨k,ht,⟨q,(ht.stable q).mpr hq,hc⟩,ht.fast err h.faint,fun w hw => ?_⟩
  exact (fine_gap σ (x ∘ idx) κ h.seed.mem l hl γ hγ ι idx K k ht w hw).mono
    fun n hn => hn (h.seed.sep n)

end AbsoluteHodge.Bridge
