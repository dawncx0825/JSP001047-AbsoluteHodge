module
public import Bridge.OffCoeff
public import Bridge.OpenNeighborhood

/-! The signed equations only need to hold near their own boundary
strata. All other terms vanish because a differentiated cutoff is
locally constant off its prescribed neighborhood. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Finset Opposite
open Compact.Axis
set_option maxHeartbeats 1450000
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]
    {ι : Type} [LinearOrder ι] [Fintype ι] (P : ι → LogPole X)
    {B : ι → Set X} (hp : ∀ i x, (P i).r x = 0 ↔ x ∈ B i)

include hp in
theorem coeff_kill (a : Finset ι) {β : Form X}
    (near : ∀ᶠ x in 𝓝ˢ {z | ∀ i ∈ a, z ∈ B i}, β.ZeroAt x) :
    ∀ᶠ R : ℝ in 𝓝 0, ∀ {ε : ℝ} (L : LogProfile R ε),
      coeff (fun i => (P i).g L) univ a * β = 0 := by
  obtain ⟨U,ho,up,lo⟩ := mem_nhdsSet_iff_exists.mp near
  have h := outside_axes P hp ho.isClosed_compl.isCompact a (fun x hx h => hx (up h))
  filter_upwards [h] with R hR ε L
  refine Form.ext_of_eqAt fun x _ => ?_
  by_cases hx : x ∈ U
  · have z : β.ZeroAt x := lo hx
    simpa only [mul_zero] using (EqAt.refl (coeff (fun i => (P i).g L) univ a) x).mul z
  · simpa only [zero_mul] using (coeff_outer P L a (hR x hx)).mul (EqAt.refl β x)

include hp in
theorem coeff_defect {n : ℤ} {k : ℕ} {α : Form X} {γ : Cube ι → Form X}
    (near : Neighborhood B n k α γ) :
    ∀ᶠ R : ℝ in 𝓝 0, ∀ a : Finset ι, a.Nonempty → a.card < k →
      ∀ {ε : ℝ} (L : LogProfile R ε),
        coeff (fun i => (P i).g L) univ a * defect γ (op a) = 0 := by
  refine eventually_all.mpr fun a => ?_
  by_cases h : a.Nonempty ∧ a.card < k
  · exact (coeff_kill P hp a (near.rel (op a) h.1 h.2)).mono fun _ e _ _ => e
  · exact Eventually.of_forall fun _ ne lt => False.elim (h ⟨ne,lt⟩)

#print axioms coeff_defect
end AbsoluteHodge.Bridge.Disk.Shore.Weights
