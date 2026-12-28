module
public import Polar.Projective

/-! For arbitrary rational middle Hodge classes, test the map to
degree two higher obtained by cupping with all ambient classes.
The test uses the original dyadic action. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory AlgebraicGeometry
open scoped Topology Common.Analytic

variable {U V T : Type} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup T] [Module ℚ T]
  {W : Rzn U} {X : Rzn V} {Z : Rzn T} {l : Filter (GalAbs ℚ)}
  {f : U →ₗ[ℚ] V →ₗ[ℚ] T}

def Intertwines (W : Rzn U) (Z : Rzn T) (f : U →ₗ[ℚ] V →ₗ[ℚ] T) (v : V) : Prop :=
  ∀ᶠ σ in 𝓝 (1 : GalAbs ℚ), ∀ z : ℚ_[2] ⊗[ℚ] U,
    Z.ρ σ (ext₂ ℚ_[2] f z (emb ℚ_[2] v)) =
      ext₂ ℚ_[2] f (W.ρ σ z) (emb ℚ_[2] v)

theorem transport_iff (hl : 𝓝 1 ≤ l) (h : W.Pair X Z f l) (v : V) :
    Intertwines W Z f v ↔
    ∀ᶠ σ in 𝓝 1, X.rhoC σ (emb ℂ v) - emb ℂ v ∈ commonKernel f := by
  constructor
  · intro hT
    filter_upwards [hT, (pair_galC h).filter_mono hl, eventually_rhoC_surjective W]
      with σ ht hg hs
    rw [mem_commonKernel]
    intro z
    obtain ⟨u, rfl⟩ := hs z
    rw [map_sub, hg, sub_eq_zero]
    induction u using induction_changeV dy with
    | add => simp only [map_add, LinearMap.add_apply, *]
    | smul => simp only [map_smul, LinearMap.smul_apply, *]
    | changeV u =>
      simpa only [← rhoC_changeV, changeV_ext₂, changeV_emb] using congrArg (changeV dy) (ht u)
  · intro hU
    filter_upwards [hU, (pair_galC h).filter_mono hl] with σ hu hg z
    have e := mem_commonKernel.mp hu (W.rhoC σ (changeV dy z))
    rw [map_sub, hg, sub_eq_zero] at e
    apply changeV_injective dy
    simpa only [← rhoC_changeV, changeV_ext₂, changeV_emb] using e

section
variable {R : Type} [CommRing R] (A : QP R) (b : R →+* Qbar) (p : ℕ)

/-- The same closed immersion works simultaneously for every rational
middle Hodge class. The right hand side does not require primitivity. -/
theorem projective_test (hp : A.Proj) (hd : A.Dim (2*p))
    (rule : Contractions (weightZero A b p)) :
    ∃ (I : Type) (_ : Fintype I) (i : A ⟶ QP.ps R I),
    IsClosedImmersion i.hom.scheme.left ∧
    ∀ v : (Betti (A.pt (arch b)) ℚ).slice (2*(p:ℤ)),
      emb ℂ v ∈ (A.realizeN b (2*(p:ℤ))).F p →
      ((∀ᶠ σ in 𝓝 1, (weightZero A b p).ρ σ (emb ℚ_[2] v) = emb ℚ_[2] v) ↔
        Intertwines (((QP.ps R I).realizeN b 2).twist 0)
          ((A.realize b).twist (0+(p:ℤ))) (ambientCup i b p) v) := by
  obtain ⟨I, hi, i, hc, g, a, he⟩ := exists_fs_cup A hp b
  refine ⟨I, hi, i, hc, ?_⟩
  intro v hv
  have h := ambientCup_pair i b p
  constructor
  · intro hf
    filter_upwards [hf, h.gal.filter_mono (nhds_le_seat b)] with σ hs hg z
    rw [← hg, hs]
  · intro ht
    have := hp
    have hm := (transport_iff (nhds_le_seat b) h v).mp ht
    have hf := (middleDuality A b p hp hd).fixed_in rule v (hodge_weightZero A b p hv)
      (commonKernel (ambientCup i b p)) hm (fun y hy h0 hc' hn =>
        primitive_test A b p hp hd g y h0 hc' hn
          (common_primitive i b p g a he (conj_mem_commonKernel hy)))
    filter_upwards [hf] with σ hs
    apply changeV_injective dy
    rw [← rhoC_changeV, changeV_emb, hs]

end
end AbsoluteHodge.Polar
