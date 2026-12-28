module
public import Bridge.ReadingWedge
public import Bridge.OffRadius

/-! Vanishing of a cutoff coefficient with a zero factor, and the
undifferentiated coefficient on a fixed compact support. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Weights
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Finset
set_option maxHeartbeats 1450000
variable {X : Type} [TopologicalSpace X] [Plots X] {ι : Type} [LinearOrder ι]
    {x : X} (g : ι → Form X)

theorem coeff_vanish (s a : Finset ι) {i : ι} (hi : i ∈ s)
    (hz : (if i ∈ a then d (g i) else g i).ZeroAt x) : (coeff g s a).ZeroAt x := by
  induction s using Finset.induction_on_min with
  | empty => simp at hi
  | insert j s l ih =>
    rw [cons_coeff g l]
    rcases mem_insert.mp hi with rfl|h
    · simpa only [zero_mul] using hz.mul (EqAt.refl (coeff g s a) x)
    · simpa only [mul_zero] using
        (EqAt.refl (if j ∈ a then d (g j) else g j) x).mul (ih h)

theorem coeff_full (s : Finset ι) (h : ∀ i ∈ s, (g i).EqAt (1 : Form X) x) :
    (coeff g s ∅).EqAt (1 : Form X) x := by
  induction s using Finset.induction_on_min with
  | empty => simp [coeff]
  | insert j s l ih =>
    rw [cons_coeff g l,if_neg (notMem_empty j)]
    simpa only [one_mul] using (h j (mem_insert_self ..)).mul
      (ih fun i hi => h i (mem_insert_of_mem hi))

variable [Fintype ι] [CManifold X] (P : ι → LogPole X) {R ε : ℝ}
    (L : LogProfile R ε)

theorem coeff_off (a : Finset ι) (h : ∃ i, (P i).r x < L.δ) :
    (coeff (fun i => (P i).g L) univ a).ZeroAt x := by
  obtain ⟨i,hi⟩ := h
  apply coeff_vanish _ _ _ (mem_univ i)
  split
  · exact inner_d _ _ hi
  · exact (P i).g_support L hi.le

theorem coeff_outer (a : Finset ι) (h : ∃ i ∈ a, R < (P i).r x) :
    (coeff (fun i => (P i).g L) univ a).ZeroAt x := by
  obtain ⟨i,ia,hi⟩ := h
  apply coeff_vanish _ _ _ (mem_univ i)
  rw [if_pos ia]
  exact outer_d _ _ hi

variable {B : ι → Set X} (hp : ∀ i x, (P i).r x = 0 ↔ x ∈ B i)
include hp in
theorem coeff_origin {K : Set X} {α : Form X} (hc : IsCompact K)
    (dis : ∀ i, Disjoint K (B i)) (support : α.SupportedIn K) :
    ∀ᶠ R : ℝ in 𝓝 0, ∀ {ε : ℝ} (L : LogProfile R ε),
      coeff (fun i => (P i).g L) univ ∅ * α = α := by
  have h : ∀ᶠ R : ℝ in 𝓝 0, ∀ i, ∀ x ∈ K, R < (P i).r x := by
    refine eventually_all.mpr fun i => ?_
    have h := outside_axes P hp hc {i} (fun x hx h =>
      Set.disjoint_left.mp (dis i) hx (h i (mem_singleton_self i)))
    simpa only [Finset.mem_singleton,exists_eq_left] using h
  filter_upwards [h] with R hR ε L
  refine Form.ext_of_eqAt fun x _ => ?_
  by_cases hx : x ∈ K
  · have u := coeff_full (x := x) (fun i => (P i).g L) univ
      (fun i _ => (P i).g_outer L (hR i x hx).le)
    simpa only [one_mul] using u.mul (EqAt.refl α x)
  · have z := support x hx
    have e := (EqAt.refl (coeff (fun i => (P i).g L) univ ∅) x).mul z
    rw [mul_zero] at e
    exact e.trans z.symm

#print axioms coeff_origin
#print axioms coeff_outer
#print axioms coeff_off
end AbsoluteHodge.Bridge.Disk.Shore.Weights
