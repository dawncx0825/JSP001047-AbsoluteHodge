module
public import Bridge.OrbitRealRelativeSupport

/-! A collar formed by three overlapping open sets. The triple
intersection is empty and the degree below the middle vanishes on
pairwise overlaps. A single fiber then detects the relative class. -/
@[expose] public noncomputable section
set_option maxHeartbeats 550000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence Betti Betti.Support Set Topology
variable {X : Type} [TopologicalSpace X] {A B C D K : Set X} (E : Set X) {i : ℤ}

theorem empty_piece (h : ∀ x, x ∉ A) (i : ℤ) : Subsingleton (piece E A i) := by
  have e : IsHomeomorph (face E A) := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨.inclusion inter_subset_left,fun z => (h _ z.property).elim⟩
  have zero (x : piece E A i) : x = 0 := by
    have hx := (pullH_bijective ℚ _ e i).injective
      ((pullH_πH ℚ _ x).trans (map_zero _).symm)
    obtain ⟨y,rfl⟩ := (exact_δH_πH ℚ _ (sub_add_cancel i 1) x).mp hx
    obtain ⟨w,rfl⟩ := (pullH_bijective ℚ _ e _).surjective y
    exact δH_pullH ..
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem open_duo (h : IsOpen A) (g : IsOpen B) :
    Duo (A ∪ B) A B (A ∩ B) :=
  ⟨subset_union_left,subset_union_right,inter_subset_left,inter_subset_right,
    subset_refl _,subset_refl _,h.preimage (subVal _).continuous,g.preimage (subVal _).continuous⟩

theorem split_vanish (h : IsOpen A) (g : IsOpen B)
    (d : Disjoint A B) (a : Subsingleton (piece E A i)) (b : Subsingleton (piece E B i)) :
    Subsingleton (piece E (A ∪ B) i) := by
  have zero (x : piece E (A ∪ B) i) : x = 0 :=
    (open_duo h g).detect E (empty_piece E (fun _ t => disjoint_left.mp d t.1 t.2) _)
      x (a.elim ..) (b.elim ..)
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem propagate (x : piece E D i) (ha : A ⊆ D) (hb : B ⊆ D)
    {S : Set X} (sa : S ⊆ A) (sb : S ⊆ B)
    (detect : Function.Injective (shrink E sb i))
    (hx : shrink E ha i x = 0) : shrink E hb i x = 0 := by
  apply detect
  rw [shrink_shrink,map_zero,← shrink_shrink E ha sa,hx,map_zero]

theorem three_caps (ha : IsOpen A) (hb : IsOpen B) (hc : IsOpen C)
    (cover : D = A ∪ B ∪ C) (miss : ∀ x ∈ A, x ∈ B → x ∉ C)
    (ab : Subsingleton (piece E (A ∩ B) (i-1)))
    (ac : Subsingleton (piece E (A ∩ C) (i-1)))
    (bc : Subsingleton (piece E (B ∩ C) (i-1)))
    {S T : Set X} (ka : K ⊆ A) (sa : S ⊆ A) (sb : S ⊆ B) (ta : T ⊆ A) (tc : T ⊆ C)
    (f : Function.Injective (shrink E ka i))
    (g : Function.Injective (shrink E sb i))
    (h : Function.Injective (shrink E tc i))
    (k : K ⊆ D) : Function.Injective (shrink E k i) := by
  subst D
  rw [injective_iff_map_eq_zero]
  intro x hx
  have van : Subsingleton (piece E ((A ∪ B) ∩ C) (i-1)) := by
    rw [union_inter_distrib_right]
    exact split_vanish E (ha.inter hc) (hb.inter hc)
      (disjoint_left.mpr fun _ u v => miss _ u.1 v.1 u.2) ac bc
  have za : shrink E (show A ⊆ A ∪ B ∪ C from subset_union_left.trans subset_union_left) i x = 0 :=
    f (by rw [shrink_shrink,hx,map_zero])
  apply (open_duo (ha.union hb) hc).detect E van
  · apply (open_duo ha hb).detect E ab
    · rw [shrink_shrink]
      exact za
    · rw [shrink_shrink]
      exact propagate E x _ _ sa sb g za
  · exact propagate E x _ _ ta tc h za

end AbsoluteHodge.Bridge.Disk.Nearby
