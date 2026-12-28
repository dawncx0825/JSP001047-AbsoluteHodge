module

public import Mathlib.Analysis.Normed.Module.Connected

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.HodgePatches
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import Mathlib.Topology.Baire.Lemmas

/-!
# Diffuse color — analyticity and countability
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate GaussManin RSys Module
open Filter Topology MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {F : Family qbar d} {n : Type} [DecidableEq n] [Fintype n]
variable {op : AddMonoid.End F.DR} {e : F.Frame n} {a w : ℤ} {ρ : F.R →+* ℂ} {A : Sky n}

variable {σ : qbar →+* ℂ} {U V D : Set ℂ}

abbrev Big (U : Set ℂ) := ¬ IsMeagre U

lemma Big.nonempty (hu : Big U) : U.Nonempty := by
  by_contra! no
  exact hu (by rw [no, IsMeagre, Set.compl_empty]; exact univ_mem)

lemma Big.mono (hu : Big U) (le : U ⊆ V) : Big V :=
  fun h ↦ hu (h.mono le)

lemma Big.select {ι : Type*} [Countable ι] (hu : Big U) (P : ι → ℂ → Prop)
    (h : ∀ z ∈ U, ∃ i, P i z) :
    ∃ i, Big {z | P i z} := by
  by_contra! no
  exact hu ((isMeagre_iUnion no).mono
    (fun z hz ↦ Set.mem_iUnion.mpr (h z hz)))

lemma diffuse (hd : IsPreconnected D) (big : Big (V ∩ D))
    (patch : ∀ z ∈ D, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ D ∧
      (Big (V ∩ U) → U ⊆ V)) :
    D ⊆ V := by
  choose P o mem sub f using fun z : D => patch z z.property
  suffices D ⊆ interior V from this.trans interior_subset
  refine hd.subset_of_closure_inter_subset isOpen_interior ?_ ?_
  · obtain ⟨T,hT,e⟩ := TopologicalSpace.isOpen_iUnion_countable P o
    have some : ∃ z, Big (V ∩ P z) := by
      by_contra! no
      apply big
      have cover : IsMeagre (⋃ z ∈ T, V ∩ P z) :=
        isMeagre_biUnion hT fun z _ ↦ no z
      simp only [← Set.inter_iUnion, e] at cover
      apply cover.mono
      exact fun z hz ↦ ⟨hz.1,Set.mem_iUnion.mpr ⟨⟨z,hz.2⟩,mem _⟩⟩
    obtain ⟨z,hz⟩ := some
    exact ⟨z,z.property,interior_maximal (f z hz) (o z) (mem z)⟩
  · rintro x ⟨cl,hx⟩
    let z : D := ⟨x,hx⟩
    have ne : (P z ∩ interior V).Nonempty :=
      mem_closure_iff.mp cl _ (o z) (mem z)
    have hb : Big (P z ∩ interior V) :=
      not_isMeagre_of_isOpen ((o z).inter isOpen_interior) ne
    exact interior_maximal (f z (hb.mono (fun _ h ↦ ⟨interior_subset h.2,h.1⟩))) (o z) (mem z)

lemma big_transc : Big {z : ℂ | Transcendental ℚ z} := by
  apply not_isMeagre_of_mem_residual
  change IsMeagre {z : ℂ | IsAlgebraic ℚ z}
  rw [← Set.biUnion_of_singleton (s := {z : ℂ | IsAlgebraic ℚ z})]
  exact isMeagre_biUnion (Algebraic.countable ℚ ℂ) fun z _ ↦
    IsNowhereDense.isMeagre (by rw [IsNowhereDense, closure_singleton, interior_singleton])

lemma Big.identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E}
    (big : Big V) (sub : V ⊆ U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (eq : Set.EqOn f g V) : Set.EqOn f g U := by
  obtain ⟨x,hx⟩ : (interior (closure V)).Nonempty := by
    by_contra! no
    exact big (IsNowhereDense.isMeagre no)
  obtain ⟨z,hz,hv⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  have on : Set.EqOn f g (U ∩ closure V) :=
    eq.of_subset_closure (hf.continuousOn.mono Set.inter_subset_left)
      (hg.continuousOn.mono Set.inter_subset_left)
      (Set.subset_inter sub subset_closure) Set.inter_subset_right
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hc (sub hv) <| mem_of_superset
    (inter_mem (ho.mem_nhds (sub hv)) (mem_interior_iff_mem_nhds.mp hz))
    (fun _ h ↦ on h)

lemma connected_domain (F : Family qbar d) (σ : qbar →+* ℂ) :
    IsPreconnected (Domain F.D σ) := by
  rw [← compl_compl (Domain F.D σ)]
  refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
  refine (Algebraic.countable ℚ ℂ).mono (fun z h ↦ ?_)
  by_contra hz
  exact h (transc F σ hz).choose_spec.2.mem

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
