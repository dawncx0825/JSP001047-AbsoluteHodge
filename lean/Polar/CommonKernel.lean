module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Galois

/-! The common right kernel of a pairing of realizations is stable under
coefficient conjugation and locally stable under the complexified dyadic
action. The latter action only has to be multiplicative near the identity. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Polar

open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter
open scoped Topology

variable {U V T : Type} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup T] [Module ℚ T]
  {W : Rzn U} {X : Rzn V} {Z : Rzn T} {l : Filter (GalAbs ℚ)}

def commonKernel (f : U →ₗ[ℚ] V →ₗ[ℚ] T) : Submodule ℂ (ℂ ⊗[ℚ] V) :=
  ⨅ z : ℂ ⊗[ℚ] U, LinearMap.ker (ext₂ ℂ f z)

variable {f : U →ₗ[ℚ] V →ₗ[ℚ] T}

theorem mem_commonKernel {x : ℂ ⊗[ℚ] V} :
    x ∈ commonKernel f ↔ ∀ z : ℂ ⊗[ℚ] U, ext₂ ℂ f z x = 0 := by
  simp only [commonKernel, Submodule.mem_iInf, LinearMap.mem_ker]

theorem emb_mem_commonKernel {v : V} (hv : ∀ z, f z v = 0) :
    emb ℂ v ∈ commonKernel f := by
  rw [mem_commonKernel]
  intro z
  induction z using induction_emb <;> simp [*]

theorem conj_mem_commonKernel {x : ℂ ⊗[ℚ] V} (hx : x ∈ commonKernel f) :
    changeV (starRingEnd ℂ) x ∈ commonKernel f := by
  rw [mem_commonKernel] at hx ⊢
  intro z
  induction z using induction_changeV (starRingEnd ℂ) with
  | changeV z => rw [← changeV_ext₂, hx, map_zero]
  | add => simp [*]
  | smul => simp [*]

theorem eventually_rhoC_surjective (W : Rzn U) :
    ∀ᶠ g in 𝓝 1, Function.Surjective (W.rhoC g) := by
  obtain ⟨H, ho, _, ha⟩ := W.exists_acts
  filter_upwards [ho.mem_nhds H.one_mem] with g hg y
  refine ⟨W.rhoC g⁻¹ y, ?_⟩
  rw [← Module.End.mul_apply, ← ha.rhoC_mul hg (H.inv_mem hg), mul_inv_cancel,
    rhoC_one, Module.End.one_apply]

theorem pair_galC (h : W.Pair X Z f l) :
    ∀ᶠ g in l, ∀ z x, ext₂ ℂ f (W.rhoC g z) (X.rhoC g x) = Z.rhoC g (ext₂ ℂ f z x) := by
  filter_upwards [h.gal] with g hg z x
  induction z using induction_changeV dy with
  | add => simp [*]
  | smul => simp [*]
  | changeV z =>
    induction x using induction_changeV dy with
    | add => simp only [map_add, *]
    | smul => simp only [map_smul, *]
    | changeV x => rw [rhoC_changeV, rhoC_changeV, ← changeV_ext₂, ← changeV_ext₂,
        rhoC_changeV, hg]

theorem eventually_commonKernel_stable (hl : 𝓝 1 ≤ l) (h : W.Pair X Z f l) :
    ∀ᶠ g in 𝓝 1, ∀ x ∈ commonKernel f, X.rhoC g x ∈ commonKernel f := by
  filter_upwards [(pair_galC h).filter_mono hl, eventually_rhoC_surjective W] with g hg hs x hx
  rw [mem_commonKernel] at hx ⊢
  intro z
  obtain ⟨u, rfl⟩ := hs z
  rw [hg, hx, map_zero]

theorem orbit_diff_mem_commonKernel (hl : 𝓝 1 ≤ l) (h : W.Pair X Z f l)
    {v : V} (hv : ∀ z, f z v = 0) :
    ∀ᶠ g in 𝓝 1, X.rhoC g (emb ℂ v) - emb ℂ v ∈ commonKernel f := by
  have hm := emb_mem_commonKernel hv
  filter_upwards [eventually_commonKernel_stable hl h] with g hg
  exact (commonKernel f).sub_mem (hg _ hm) hm

end AbsoluteHodge.Polar
