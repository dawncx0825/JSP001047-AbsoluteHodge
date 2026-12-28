module
public import Polar.GeoOrbit
import Mathlib.FieldTheory.Galois.Infinite

/-! Choose one finite Galois field for the entire rational Hodge subspace
in a fixed degree. The field can be enlarged to contain a chosen number field. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def hodgeSpace (Z : Rzn V) : Submodule ℚ V :=
  ((Z.F 0).restrictScalars ℚ).comap (emb ℂ)

theorem uniform_fixed (Z : Rzn V)
    (h : ∀ v : V, emb ℂ v ∈ Z.F 0 → ∀ᶠ g in 𝓝 1, Z.rhoC g (emb ℂ v) = emb ℂ v) :
    ∀ᶠ g in 𝓝 1, ∀ v : V, emb ℂ v ∈ Z.F 0 → Z.ρ g (emb ℚ_[2] v) = emb ℚ_[2] v := by
  have := Z.finite
  let B := finBasis ℚ (hodgeSpace Z)
  have hb : ∀ᶠ g in 𝓝 1, ∀ i, Z.rhoC g (emb ℂ (B i).val) = emb ℂ (B i).val :=
    eventually_all.mpr fun i => h _ (B i).property
  filter_upwards [hb] with g hg v hv
  apply changeV_injective dy
  rw [← rhoC_changeV, changeV_emb]
  let j := emb ℂ ∘ₗ (hodgeSpace Z).subtype
  have eq : ((Z.rhoC g).restrictScalars ℚ) ∘ₗ j = j := B.ext hg
  exact DFunLike.congr_fun eq (⟨v,hv⟩ : hodgeSpace Z)

theorem uniform_field (Z : Rzn V)
    (h : ∀ v : V, emb ℂ v ∈ Z.F 0 → ∀ᶠ g in 𝓝 1, Z.rhoC g (emb ℂ v) = emb ℂ v)
    (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] :
    ∃ L : FiniteGaloisIntermediateField ℚ Qbar, K ≤ L.toIntermediateField ∧
      ∀ g ∈ L.toIntermediateField.fixingSubgroup, ∀ v : V, emb ℂ v ∈ Z.F 0 →
        Z.ρ g (emb ℚ_[2] v) = emb ℚ_[2] v := by
  have hf : ∀ᶠ g in 𝓝 (1 : GalAbs ℚ), g ∈ K.fixingSubgroup :=
    K.fixingSubgroup_isOpen.mem_nhds K.fixingSubgroup.one_mem
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
    (hf.and (uniform_fixed Z h))
  refine ⟨L, ?_, fun g hg => (hL hg).2⟩
  have le : L.toIntermediateField.fixingSubgroup ≤ K.fixingSubgroup := fun _ hg => (hL hg).1
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup L.toIntermediateField,
    IntermediateField.mem_fixedField_iff]
  exact fun g hg => (K.mem_fixingSubgroup_iff g).mp (le hg) x hx

end AbsoluteHodge.Polar
