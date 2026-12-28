module
public import Bridge.SeedPreserve
public import Bridge.SeedJoinLow
public import Bridge.SeedRaw
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds

/-! Uniform sampling near an arbitrary center. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds
open scoped Topology
variable {ι σ : Type}

def splitParts (b : ι → ℂ) : Sum ι ι → ℝ :=
  Sum.elim (fun i => (b i).re) (fun i => (b i).im)

theorem continuous_splitParts : Continuous (@splitParts ι) := by
  apply continuous_pi
  rintro (i|i) <;> simp only [splitParts,Sum.elim_inr,Sum.elim_inl] <;> fun_prop

@[simp] theorem join_split (b : ι → ℂ) : joinParts (splitParts b) = b := by
  funext i
  exact Complex.re_add_im _

def pairCoords (idx : σ → ι) (b : ι → ℂ) : σ ⊕ ι → ℂ := Sum.elim (b ∘ idx) b

def unpack (y : (σ ⊕ ι) ⊕ (σ ⊕ ι) → ℝ) : ι → ℂ := joinParts y ∘ Sum.inr

theorem continuous_unpack : Continuous (@unpack ι σ) :=
  continuous_pi fun i => (continuous_apply (Sum.inr i)).comp continuous_joinParts

theorem continuous_pair (idx : σ → ι) : Continuous (pairCoords idx) := by
  apply continuous_pi
  rintro (j|i) <;> exact continuous_apply _

variable [Fintype ι]

theorem cell_near (idx : σ → ι) {v err : ℕ → ℝ}
    (hv : Tendsto v atTop atTop) (he : Tendsto err atTop (𝓝 0))
    {x : ι → ℂ} {U : Set (ι → ℂ)} (hu : U ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ∀ b : ι → ℂ, ‖b - x‖ ≤ err n →
      ∀ y, sameSigns (v n) (splitParts (pairCoords idx b)) y → unpack y ∈ U := by
  let T := {z : ℕ × (ι → ℂ) × ((σ ⊕ ι) ⊕ (σ ⊕ ι) → ℝ) //
    ‖z.2.1 - x‖ ≤ err z.1 ∧ sameSigns (v z.1) (splitParts (pairCoords idx z.2.1)) z.2.2}
  let a : T → ℕ := fun t => t.1.1
  let b : T → ι → ℂ := fun t => t.1.2.1
  let y : T → (σ ⊕ ι) ⊕ (σ ⊕ ι) → ℝ := fun t => t.1.2.2
  let l := comap a atTop
  have ha : Tendsto a l atTop := tendsto_comap
  have hb : Tendsto b l (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => t.2.1) (he.comp ha)
  have hy : Tendsto y l (𝓝 (splitParts (pairCoords idx x))) :=
    sameSigns.limit (hv.comp ha)
      ((continuous_splitParts.comp (continuous_pair idx)).continuousAt.tendsto.comp hb)
      (Eventually.of_forall fun t => t.2.2)
  have hz : Tendsto (unpack ∘ y) l (𝓝 x) := by
    have h := continuous_unpack.continuousAt.tendsto.comp hy
    change Tendsto (unpack ∘ y) l (𝓝 (joinParts (splitParts (pairCoords idx x)) ∘ Sum.inr)) at h
    rw [join_split] at h
    exact h
  obtain ⟨A,hA,h⟩ := hz hu
  exact (show ∀ᶠ n in atTop, n ∈ A from hA).mono fun n hn z hz t ht =>
    h (show (⟨(n,z,t),hz,ht⟩ : T) ∈ a ⁻¹' A from hn)

end AbsoluteHodge.Bridge.SeedRetention

