module

public import Geometry.Arithmetic
public import Geometry.Arc

/-! Coordinate slicing on a Hodge locus. The arithmetic assertion is
needed only for isolated points of slices over the field of constants.
No irreducible component has to be defined over that field in advance. -/

@[expose] public section
namespace AbsoluteHodge
open Set Topology Filter

variable (K : Type) [Field K] [Algebra K ℂ] {ι : Type} [Fintype ι]

def sliceAt (S : Set (ι → ℂ)) (I : Finset ι) (x : ι → ℂ) : Set (ι → ℂ) :=
  {y | y ∈ S ∧ ∀ i ∈ I, y i = x i}

/-- Every marked germ supplies a nonempty piece of the coordinate slice
cut out locally by holomorphic equations. Only isolated points of that
piece must be arithmetic. -/
def MarkedSlices (S : Set (ι → ℂ)) : Prop :=
  ∀ (x : ι → ℂ), x ∈ S → ∀ (I : Finset ι), (∀ i ∈ I, x i ∈ range (algebraMap K ℂ)) →
    ∀ U, IsOpen U → x ∈ U →
      ∃ T ⊆ U ∩ sliceAt S I x, T.Nonempty ∧ Analytic.Cut T ∧
        ∀ y ∈ T, Analytic.Iso T y → ∀ j, y j ∈ range (algebraMap K ℂ)

theorem slice_density (hd : DenseRange (algebraMap K ℂ)) {S : Set (ι → ℂ)}
    (hi : MarkedSlices K S) :
    S ⊆ closure (rationalCoords K S) := by
  classical
  intro x hx
  apply mem_closure_iff.mpr
  intro U hu hxU
  let B := Finset.univ.filter (fun I : Finset ι =>
    ∃ z ∈ U ∩ S, ∀ i ∈ I, z i ∈ range (algebraMap K ℂ))
  have hb : B.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, ⟨hxU,hx⟩, by simp⟩⟩
  obtain ⟨I,hI,hmax⟩ := Finset.exists_max_image B Finset.card hb
  obtain ⟨z,⟨hzU,hz⟩,hK⟩ := (Finset.mem_filter.mp hI).2
  obtain ⟨T,hT,ht,hc,har⟩ := hi z hz I hK U hu hzU
  by_cases hex : ∃ y ∈ T, Analytic.Iso T y
  · obtain ⟨y,hy,hy'⟩ := hex
    choose w hw using har y hy hy'
    exact ⟨y,(hT hy).1,(hT hy).2.1,w,(funext hw).symm⟩
  push Not at hex
  obtain ⟨g,hg,hgt,hne⟩ := Analytic.arc_of_no_iso hc ht hex
  exfalso
  apply hne
  suffices ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, g t j = g 0 j from this.mono fun _ h => funext h
  apply eventually_all.mpr
  intro j
  by_cases hj : j ∈ I
  · exact hgt.mono fun _ h =>
      ((hT h).2.2 j hj).trans ((hT hgt.self_of_nhds).2.2 j hj).symm
  let e : ℂ → ℂ := fun t => g t j
  have ha : AnalyticAt ℂ e 0 := ((ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp hg
  rcases ha.eventually_constant_or_nhds_le_map_nhds with h|h
  · exact h
  have im : e '' {t | g t ∈ T} ∈ 𝓝 (e 0) := h (Filter.image_mem_map hgt)
  obtain ⟨O,ho,hop,he⟩ := mem_nhds_iff.mp im
  obtain ⟨c,hc⟩ := hd.exists_mem_open hop ⟨_,he⟩
  obtain ⟨t,ht,he'⟩ := ho hc
  obtain ⟨hut,hst,het⟩ := hT ht
  have hbig : insert j I ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, g t,⟨hut,hst⟩,?_⟩
    intro i him
    rcases Finset.mem_insert.mp him with rfl|him
    · exact ⟨c,he'.symm⟩
    · rw [het i him]
      exact hK i him
  have h := hmax _ hbig
  rw [Finset.card_insert_of_notMem hj] at h
  exact False.elim (Nat.not_succ_le_self _ h)

end AbsoluteHodge
