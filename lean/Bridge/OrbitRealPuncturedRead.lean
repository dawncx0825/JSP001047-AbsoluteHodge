module
public import Bridge.OrbitRealPuncturedCaps

/-! A directly checkable local criterion for specialization. We use
the punctured disk as the overlap with the complement of the central
fiber. The base parameter need only be continuous over the chosen disk. -/
@[expose] public noncomputable section
set_option maxHeartbeats 570000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence Betti Betti.Support Set Topology Metric
variable {X : Type} [TopologicalSpace X] {E : Set X} {p : X → ℂ} {r : ℝ} {i : ℤ}

abbrev fiber (p : X → ℂ) (z : ℂ) := p ⁻¹' {z}

abbrev place {U : Set ℂ} {z : ℂ} (h : z ∈ U) (p : X → ℂ) :
    fiber p z ⊆ p ⁻¹' U := preimage_mono (singleton_subset_iff.mpr h)

structure Detection (p : X → ℂ) (E : Set X) (r : ℝ) (i : ℤ) : Prop where
  pos : 0 < r
  op (U : Set ℂ) : IsOpen U → U ⊆ ball 0 r → IsOpen (p ⁻¹' U)
  closed : IsClosed (fiber p 0)
  global : Subsingleton (piece E univ i)
  boundary (z) (h : z ∈ ball (0:ℂ) r) (j : ℤ) :
    Function.Bijective (pullH ℚ (rim E (place h p)) j)
  low (z) (h : z ∈ ball (0:ℂ) r) (ne : z ≠ 0) :
    Subsingleton (piece E (fiber p z) (i-1))
  ordinary (U : Set ℂ) (hu : Cap r U) (z) (h : z ∈ U) (j : ℤ) :
    Function.Injective (shrink E (place h p) j)

namespace Detection
variable (s : Detection p E r i)

include s in
theorem vanishing {U : Set ℂ} (h : Cap r U) (n : U.Nonempty) :
    Subsingleton (piece E (p ⁻¹' U) (i-1)) := by
  obtain ⟨z,hz⟩ := n
  have := s.low z (h.small hz) (fun e => h.punctured (e ▸ hz))
  exact (s.ordinary _ h _ hz _).subsingleton

include s in
theorem exists_fiber :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ h : z ∈ ball (0:ℂ) r, Function.Injective (pullH ℚ (inc (place h p)) i) := by
  obtain ⟨A,B,C,a,b,c,cover,miss,ab,ac,bc⟩ := caps s.pos
  have openA := s.op _ a.op a.small
  have openB := s.op _ b.op b.small
  have openC := s.op _ c.op c.small
  let T := p ⁻¹' ball 0 r
  let S := (fiber p 0)ᶜ
  have go : Duo univ T S (T ∩ S) := by
    have e : T ∪ S = univ := eq_univ_of_forall fun x =>
      or_iff_not_imp_right.mpr fun n => by
        change p x ∈ ball 0 r
        rw [show p x = 0 from not_not.mp n]; exact mem_ball_self s.pos
    exact ⟨subset_univ _,subset_univ _,inter_subset_left,inter_subset_right,e.ge,subset_refl _,
      (s.op _ isOpen_ball (subset_refl _)).preimage (subVal _).continuous,
      s.closed.isOpen_compl.preimage (subVal _).continuous⟩
  have eq : T ∩ S = p ⁻¹' A ∪ p ⁻¹' B ∪ p ⁻¹' C := by
    rw [← preimage_union,← preimage_union,← cover]
    rfl
  obtain ⟨x,xa,xb⟩ := ab
  obtain ⟨y,ya,yc⟩ := ac
  have k : fiber p x ⊆ T ∩ S := by
    rw [eq]
    exact (place xa p).trans (subset_union_left.trans subset_union_left)
  have hf : Function.Injective (shrink E k i) := by
    refine three_caps E openA openB openC eq (fun x => miss (p x))
      (s.vanishing (a.inter b) ⟨x,xa,xb⟩)
      (s.vanishing (a.inter c) ⟨y,ya,yc⟩) (s.vanishing (b.inter c) bc)
      (place xa p) (place xa p) (place xb p) (place ya p) (place yc p)
      (s.ordinary _ a x xa i) (s.ordinary _ b x xb i) (s.ordinary _ c y yc i) _
  exact ⟨x,fun e => a.punctured (e ▸ xa),a.small xa,
    go.fiber E k s.global (s.boundary _ (a.small xa) _).injective
      (s.boundary _ (a.small xa) _).surjective hf⟩

end Detection
end AbsoluteHodge.Bridge.Disk.Nearby
