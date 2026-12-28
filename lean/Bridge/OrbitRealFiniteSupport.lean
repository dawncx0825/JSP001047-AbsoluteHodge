module
public import Bridge.OrbitRealSpecial
public import OAI.NumberTheory.Transcendence.Geo.Betti.Normal
public import OAI.NumberTheory.Transcendence.Geo.Betti.Triple

/-! Finite-support part of the argument in OAI.NumberTheory.Transcendence.Geo.Cycle.Disk
(lines 32–53 and 72–125), adapted under a separate namespace. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.FiniteSupport
open Set Topology OAI.NumberTheory.Transcendence Betti
section

variable {X Y P : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  {R : Type} [Ring R] {i : ℤ} {s : Set X} {t : Set Y}

private lemma relId (R : Type) [Ring R] (i : ℤ) (X : Type) [TopologicalSpace X] :
    Subsingleton (relCohom R (ContinuousMap.id X) i) := by
  have h := exact_relPull_relPull R (.id X) (.id X) (.id X) rfl i
  rw [relPullH_id] at h
  exact ⟨fun x y => sub_eq_zero.mp ((h (x - y)).mpr ⟨_,rfl⟩)⟩

lemma subH_univ_singleton : Subsingleton (subH R (univ : Set X) i) := by
  have := relId R i X
  exact (subEquiv R (.id X) univ .id (range_id) i).injective.subsingleton

lemma subPull_zero_of_range (f : C(X,Y)) (h : MapsTo f s t) (hf : range f ⊆ t)
    (x : subH R t i) :
    subPull R f h i x = 0 := by
  have h' : MapsTo f univ t := fun _ _ => hf (mem_range_self _)
  rw [← subForget_subPull R (subset_univ s) f h',
    subH_univ_singleton.allEq (subPull R f h' i x) 0, map_zero]

end

open Analytic

variable {X : Type} [TopologicalSpace X] {a : ℕ}

/-- Finite support built out of singleton supports. -/
lemma finite_support [Plots X] {S : Set X}
    (hreg : BettiRegular X) (hf : S.Finite)
    (h : ∀ x ∈ S, PureSupport a ({x} : Set X)) :
    PureSupport a S := by
  have := hreg.t2
  have : Finite S := hf
  refine ⟨hreg, .discrete, hf.isClosed, fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := (h x hx).normal x rfl
  refine ⟨z, hz.congr_support ?_⟩
  have ho := (hf.sdiff (t := {x})).isClosed.isOpen_compl
  filter_upwards [ho.mem_nhds (show x ∈ (S \ {x})ᶜ from fun hy => hy.2 rfl)] with y hy
  apply propext
  exact ⟨fun e => (show y = x from e).symm ▸ hx, fun hy' => by
    by_contra h; exact hy ⟨hy',h⟩⟩

variable (R : Type) [CommRing R]

lemma theta_finite [ThetaPurity] [Plots X] {S : Set X} [Fintype S]
    (hreg : BettiRegular X) (h : ∀ x ∈ S, PureSupport a ({x} : Set X)) :
    theta R a S =
      ∑ x : S, subForget R (compl_subset_compl.mpr
        (singleton_subset_iff.mpr x.property)) _ (theta R a {x.val}) := by
  have := hreg.t2
  have hf : S.Finite := S.toFinite
  have hs := finite_support hreg hf h
  apply ThetaPurity.detected hs
  intro x hx
  let U := (S \ {x})ᶜ
  have hU : IsOpen U := (hf.sdiff (t := {x})).isClosed.isOpen_compl
  have ex : subVal U ⁻¹' {x} = subVal U ⁻¹' S := by
    apply Subset.antisymm (preimage_mono (singleton_subset_iff.mpr hx))
    intro y hy
    by_contra h
    exact y.property ⟨hy,h⟩
  refine ⟨U, hU, fun hy => hy.2 rfl, ?_⟩
  rw [map_sum, Fintype.sum_eq_single ⟨x,hx⟩]
  · rw [subPull_subForget]
    have hg := (hs.subtype hU).subPull_theta R hs (hs.normal.transverse_subVal hU)
    have hg' := (hs.subtype hU).subPull_theta R (h x hx)
      ((h x hx).normal.transverse ex fun y _ => .subtype_val (hU.mem_nhds y.2))
    exact hg.trans hg'.symm
  · intro y hy
    rw [subPull_subForget]
    apply subPull_zero_of_range
    rintro _ ⟨z,rfl⟩ (e : z.val = y.val)
    exact z.property (e.symm ▸ (show y.val ∈ S \ {x} from
      ⟨y.2, fun hz => hy (Subtype.ext hz)⟩))

end AbsoluteHodge.Bridge.Disk.FiniteSupport
