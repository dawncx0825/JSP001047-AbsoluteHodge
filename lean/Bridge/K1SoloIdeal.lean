module
public import Bridge.K1TurnSupply
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.ModeBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTests
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTestsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.ThreeVolumesProofs
import Bridge.K1Optics
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.IdealProofs

/-! The single-sector tangent estimate and its exact finite presentations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison ModeEstimates
open Schanuel.Circuit Schanuel.Presentation VolumeComparison Filter Topology
open scoped Alphabet

attribute [local instance] OriginalSpaceLaws.holds Ideals.holds

theorem present_slides : Slides := by
  have h : FlagTests.PresentationLaws := FlagTests.PresentationLaws.of_prerequisites
    TensorArrays.TabletCalculus.holds TensorArrays.Quotation.of_prerequisites
  exact Slides.of_prerequisites TensorArrays.Strike.Laws.holds

attribute [local instance] present_slides

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {z : TestBlocks V} {L : WindingLayout z a} {F : ThermalInput}
    [Fact (FlagTests.FlagTemplateLaws F.C)] {k η J T : ℝ}

theorem solo_ideal (hk : 1 < F.k) (hj : 0 ≤ J) (ht : 0 ≤ T)
    (t : Tent V) (k η : ℝ) (n : ℕ) (β : Equiv.Perm L.X) :
    √2 * TorchScene.amp F n L.rack.partition J (J+T) ≤
      Rect.tanShift (L.sweepPerm F t k η n β) (hallO F.C _)
         (F.stepRead n L.rack.partition J (J+T)) (hallO F.C _) +
      idealErr (Nat.card (AllReal z.rank)) (t.peak z) F.k n (J+T) := by
  have h := WindingLayout.sweepPerm_paint (L := L) (t := t) F k η n β
  exact Ideals.lowerShift (F := F) (hot := false) Fact.out hk
    (h.mono fun _ ready => ready.made) 0 hj (le_add_of_nonneg_right ht) (by simp)

variable {e : ℕ+} {j : I} {m : L.LoopData t e} {p : a.Choice j}
    {n : ℕ} {s : ℂ} {S : Bool → ℝ} {hd : Depth t S} {v : t.Eye} {P A : ℝ}

set_option maxHeartbeats 1200000 in
theorem solo_console (hk : 1 < F.k) (hj : 0 ≤ J) (ht : 0 ≤ T)
    (hp : a.Acts p t.g) (h : m.Acoustic p F k η n s hd v P A) :
    let b := hd.annulusPair v e
    ∃ (D : Console F (L.stageAx F k η n)) (valid : D.Valid b),
      D.A = A ∧ D.Exact ∧ D.Aimed b ∧ D.Stable b ∧
      √2 * TorchScene.amp F n L.rack.partition J (J+T) ≤
        D.dtan + idealErr (Nat.card (AllReal z.rank)) (t.peak z) F.k n (J+T) ∧
      ∀ θ, dist (valid.phase θ false) (valid.phase θ true) =
        Rect.shift (h.polished.phase θ) (hallO F.C _)
          (F.stepRead n L.rack.partition J (J+T)) (hallO F.C _) := by
  intro b
  let x := Slide.step F n L.rack.partition J (J+T)
  let β := L.beta t p s v.z
  let u := L.sweepPerm F t k η n β
  have fine : x.Fine := Slides.step Fact.out n L.rack.partition J (J+T)
  have law := Slides.solo h.polished u fine
  refine ⟨_,law.valid,rfl,law.exact,law.aimed (h.fast hp),law.stable h.deckOne,?_,?_⟩
  · rw [law.tan]
    exact solo_ideal (L := L) hk hj ht t k η n β
  · intro θ
    rw [(law.at_phase θ).1,(law.at_phase θ).2]
    rfl

end AbsoluteHodge.Bridge.K1
