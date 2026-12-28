module
public import OAI.NumberTheory.Transcendence.Lefschetz.Support
public import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-! Mayer-Vietoris for cohomology relative to a fixed boundary,
including arbitrary open covers of a subspace. -/
@[expose] public noncomputable section
set_option maxHeartbeats 570000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence Betti Betti.Support Set Topology
variable {X : Type} [TopologicalSpace X] {A B C D : Set X}

structure Duo (A B C D : Set X) : Prop where
  top : B ⊆ A
  left : C ⊆ A
  right : D ⊆ B
  bot : D ⊆ C
  cover : A ⊆ B ∪ C
  meet : B ∩ C ⊆ D
  open₁ : IsOpen (part A B)
  open₂ : IsOpen (part A C)

namespace Duo
variable (h : Duo A B C D)

theorem open_inc (e : B ⊆ A) (o : IsOpen (part A B)) : IsOpenEmbedding (inc e) := by
  refine ⟨.inclusion e,?_⟩
  rw [show range (inc e) = part A B from
    Set.ext fun x => ⟨by rintro ⟨y,rfl⟩;exact y.property,fun hy => ⟨⟨x.val,hy⟩,rfl⟩⟩]
  exact o

theorem cart :
    Cx.IsCart (pull ℚ (inc h.top)) (pull ℚ (inc h.left)) (pull ℚ (inc h.right))
      (pull ℚ (inc h.bot)) := by
  have p : TopCart (inc h.bot) (inc h.right) (inc h.left) (inc h.top) := by
    refine TopCart.of_isEmbedding (.inclusion h.bot) (.inclusion h.top) (inc h.left).continuous
      (fun _ => rfl) ?_
    rintro x ⟨y,hy⟩
    have e : y.val = x.val := congrArg Subtype.val hy
    exact ⟨⟨x.val,h.meet ⟨e ▸ y.property,x.property⟩⟩,rfl⟩
  have q := relPull_opens (A := ℚ) (inc h.bot) (inc h.top) (inc h.left) (inc h.right) p
    (open_inc h.top h.open₁) (open_inc h.left h.open₂) (by
      intro x
      exact (h.cover x.property).imp (fun hx => ⟨⟨x.val,hx⟩,rfl⟩) (fun hx => ⟨⟨x.val,hx⟩,rfl⟩))
  exact ⟨by rw [← pull_comp,← pull_comp];rfl,q⟩

variable (E : Set X)

include h in
theorem cut : Duo (A ∩ E) (B ∩ E) (C ∩ E) (D ∩ E) where
  top := inter_subset_inter h.top (subset_refl E)
  left := inter_subset_inter h.left (subset_refl E)
  right := inter_subset_inter h.right (subset_refl E)
  bot := inter_subset_inter h.bot (subset_refl E)
  cover _ x := (h.cover x.1).imp (fun m => ⟨m,x.2⟩) (fun m => ⟨m,x.2⟩)
  meet _ x := ⟨h.meet ⟨x.1.1,x.2.1⟩,x.1.2⟩
  open₁ := by
    have eq : part (A ∩ E) (B ∩ E) = inc inter_subset_left ⁻¹' part A B :=
      Set.ext fun x => ⟨fun t => t.1,fun t => ⟨t,x.property.2⟩⟩
    rw [eq]
    exact h.open₁.preimage (inc _).continuous
  open₂ := by
    have eq : part (A ∩ E) (C ∩ E) = inc inter_subset_left ⁻¹' part A C :=
      Set.ext fun x => ⟨fun t => t.1,fun t => ⟨t,x.property.2⟩⟩
    rw [eq]
    exact h.open₂.preimage (inc _).continuous

end Duo
variable (E : Set X)

abbrev face (A : Set X) := inc (inter_subset_left (s := A) (t := E))

abbrev piece (A : Set X) (i : ℤ) := relCohom ℚ (face E A) i

abbrev shrink (l : B ⊆ A) (i : ℤ) : piece E A i →ₗ[ℚ] piece E B i :=
  relPullH ℚ _ _ (inc l) (inc (inter_subset_inter l (subset_refl E))) rfl i

abbrev shrinkC (l : B ⊆ A) :=
  relPull ℚ (face E B) (face E A) (inc l) (inc (inter_subset_inter l (subset_refl E))) rfl

theorem Duo.relative (h : Duo A B C D) :
    Cx.IsCart (shrinkC E h.top) (shrinkC E h.left) (shrinkC E h.right) (shrinkC E h.bot) :=
  Cx.IsCart.fibers (α := pull ℚ (face E A)) (β := pull ℚ (face E B))
    (γ := pull ℚ (face E C)) (ε := pull ℚ (face E D))
    (by rw [← pull_comp,← pull_comp];rfl) (by rw [← pull_comp,← pull_comp];rfl)
    (by rw [← pull_comp,← pull_comp];rfl) (by rw [← pull_comp,← pull_comp];rfl)
    h.cart (h.cut E).cart

end AbsoluteHodge.Bridge.Disk.Nearby
