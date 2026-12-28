module
public import Bridge.OrbitRealRelativeMV

/-! The support argument. A class extending across the disk and zero
on one ordinary fiber can be made relative to the base locus. If the
annulus detects this relative class, Mayer-Vietoris extends it by zero
to a global class with compact support, forcing vanishing. -/
@[expose] public noncomputable section
set_option maxHeartbeats 550000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence Betti Betti.Support Set Topology
variable {X : Type} [TopologicalSpace X] {A B C D K : Set X} (E : Set X) {i : ℤ}

abbrev rim (h : B ⊆ A) := inc (inter_subset_inter h (subset_refl E))

theorem shrink_shrink (h : B ⊆ A) (k : D ⊆ B) (y : piece E A i) :
    shrink E k i (shrink E h i y) = shrink E (k.trans h) i y :=
  relPullH_comp_apply ℚ _ _ _ _ _ _ _ _ _ _

theorem shrink_abs (h : B ⊆ A) (y : piece E A i) :
    πH ℚ (face E B) i (shrink E h i y) =
      pullH ℚ (inc h) i (πH ℚ (face E A) i y) :=
  πH_relPullH ℚ _ _ _ _ _ _

theorem lift_zero (h : K ⊆ B) (hb : Function.Injective (pullH ℚ (rim E h) i))
    (hl : Function.Surjective (pullH ℚ (rim E h) (i-1))) (x : cohom ℚ B i)
    (z : pullH ℚ (inc h) i x = 0) :
    ∃ y : piece E B i, πH ℚ (face E B) i y = x ∧ shrink E h i y = 0 := by
  have hz : pullH ℚ (face E B) i x = 0 := by
    apply hb
    rw [map_zero,← pullH_comp_apply]
    exact (pullH_comp_apply ℚ (inc h) (face E K) x).trans (by rw [z,map_zero])
  obtain ⟨y,hy⟩ := (exact_πH_pullH ℚ (face E B) i x).mp hz
  have ey : πH ℚ (face E K) i (shrink E h i y) = 0 := by rw [shrink_abs,hy,z]
  obtain ⟨w,hw⟩ := (exact_δH_πH ℚ (face E K) (sub_add_cancel i 1) _).mp ey
  obtain ⟨a,rfl⟩ := hl w
  refine ⟨y - δH ℚ (face E B) (sub_add_cancel i 1) a,?_,?_⟩
  · rw [map_sub,πH_δH,sub_zero,hy]
  · rw [map_sub,sub_eq_zero]
    exact hw.symm.trans (relPullH_δH ℚ (face E K) (face E B) (inc h) (rim E h)
      rfl (sub_add_cancel i 1) a).symm

theorem Duo.support (p : Duo A B C D) (y : piece E B i)
    (hy : shrink E p.right i y = 0) : ∃ x : piece E A i, shrink E p.top i x = y := by
  obtain ⟨x,hx,_⟩ := ((p.relative E).mid_exact y 0).mp (hy.trans (map_zero _).symm)
  exact ⟨x,hx⟩

theorem Duo.detect (p : Duo A B C D) (hs : Subsingleton (piece E D (i-1))) (x : piece E A i)
    (l : shrink E p.top i x = 0) (r : shrink E p.left i x = 0) : x = 0 :=
  (p.relative E).joint_inj (sub_add_cancel i 1) hs
    (l.trans (map_zero _).symm) (r.trans (map_zero _).symm)

theorem Duo.fiber (p : Duo A B C D) (k : K ⊆ D) (van : Subsingleton (piece E A i))
    (hb : Function.Injective (pullH ℚ (rim E (k.trans p.right)) i))
    (hl : Function.Surjective (pullH ℚ (rim E (k.trans p.right)) (i-1)))
    (collar : Function.Injective (shrink E k i)) :
    Function.Injective (pullH ℚ (inc (k.trans p.right)) i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl,hy⟩ := lift_zero E _ hb hl x hx
  obtain ⟨w,hw⟩ := p.support E y (collar (by rw [shrink_shrink,hy,map_zero]))
  rw [← hw,van.elim w 0,map_zero,map_zero]

end AbsoluteHodge.Bridge.Disk.Nearby
