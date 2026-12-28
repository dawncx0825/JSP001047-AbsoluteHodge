module
public import Bridge.SeedSkin
public import Bridge.SeedInjective
public import Bridge.SeedBranchCost
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Descent
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.AnalyticLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.GapTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.FineCoordinates

/-! The complex algebraic branch for every seed and every prescribed
number field. The disk is connected and the center is generic on the
selected component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds SeedRetention

theorem lift_sheet {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι}
    {x : ι → ℂ} {K err : ℝ} {e : Equations idx} (hs : onSheet x e K err)
    (ha : AlgebraicIndependent ℚ (x ∘ idx))
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] :
    ∃ S : Skin ℂ e, S.Respects L x ∧
      Module.finrank ℚ S.E ≤ Module.finrank ℚ L * e.degree ∧
      Nonempty (ArchSheet S x K err) := by
  obtain ⟨b,hb,hu⟩ := hs
  have ho : IsOpen (omega (x ∘ idx) K) := Metric.isOpen_ball
  have hc : IsPreconnected (omega (x ∘ idx) K) :=
    (convex_ball (x ∘ idx) (Real.exp (-K))).isPreconnected
  have hm : x ∘ idx ∈ omega (x ∘ idx) K := Metric.mem_ball_self (Real.exp_pos _)
  obtain ⟨hsol,_,hsel,hsp⟩ := hu _ hm
  obtain ⟨S,z,hle,hdeg,hz,_⟩ := hsol.skin L
  have hinj := skin_injective S z (by rw [hz,hsel];exact ha)
  have hr := skin_respects S L hle (x := x) z hinj (by rw [hz]; exact hsp)
  have hb' : ∀ t ∈ omega (x ∘ idx) K, e.Solves (b t ∘ idx) (b t) := by
    intro t ht
    rw [(hu t ht).2.2.1]
    exact (hu t ht).1
  obtain ⟨y,hy,hy'⟩ := S.Z.face.lift_analytic ho hc hb hb' hm z hz
  refine ⟨S,hr,hdeg,⟨y,hy',?_,?_⟩⟩
  · intro t ht j
    change (y t ∘ S.Z.b) (idx j) = t j
    rw [hy t ht]
    exact congrFun (hu t ht).2.2.1 j
  · intro t ht
    rw [hy t ht]
    exact (hu t ht).2.1

theorem algebraic_branch : Branch := by
  intro σ _ ι _ idx s x κ e h L _
  obtain ⟨err,he,hb⟩ := sheet Gaps.of_prerequisites.1 CoordsArch.of_prerequisites h
  obtain ⟨q,hq,hc⟩ := branch_cost (cheap Costs.of_prerequisites h) (Module.finrank ℚ L)
  refine ⟨q,err,hq,he,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨S,hr,hd,ha⟩ := lift_sheet hn (independent h) L
  exact ⟨(hc n).1,S,hr,(Nat.cast_le.mpr hd).trans (hc n).2,ha⟩

end AbsoluteHodge.Bridge
