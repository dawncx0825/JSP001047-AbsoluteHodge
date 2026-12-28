module
public import Polar.Cross

/-! Apply the self-paired contraction argument to the sum of two
complementary degrees. Only a witness in the other degree is needed. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter
open scoped Topology

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {X : Rzn V} {Y : Rzn W} {l : Filter (GalAbs ℚ)}

theorem cross_fixed (hl : 𝓝 1 ≤ l) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    [B.IsPerfPair] (hB : X.Pair Y Rzn.unit B l)
    (rule : Contractions (X.prod Y))
    (sep : ∀ P : Submodule ℚ (V × W), P.baseChange ℂ ≤ (X.prod Y).F 0 →
      Disjoint (P.baseChange ℂ) ((X.prod Y).F 1))
    (h : ∀ y ∈ X.F 0, changeV (starRingEnd ℂ) y ∈ X.F 0 → y ≠ 0 →
      (∀ᶠ σ in 𝓝 1, X.rhoC σ y = y) →
      ∃ z, (∀ᶠ σ in 𝓝 1, Y.rhoC σ z = z) ∧
        extendedCross ℂ B (changeV (starRingEnd ℂ) y) z ≠ 0)
    (v : V) (hv : emb ℂ v ∈ X.F 0) :
    ∀ᶠ σ in 𝓝 1, X.rhoC σ (emb ℂ v) = emb ℂ v := by
  let Z := X.prod Y
  let D := crossDuality hl B hB
  have := Z.finite
  let a := LinearMap.fst ℚ V W
  let b := LinearMap.snd ℚ V W
  let j := LinearMap.inr ℚ V W
  have ha := (X.hom_fst (l := 𝓝 1) Y).galC
  have hb := (X.hom_snd (l := 𝓝 1) Y).galC
  have hj := (X.hom_inr (l := 𝓝 1) Y).galC
  have h0 : emb ℂ (v, (0 : W)) ∈ Z.F 0 := by
    rw [prod_F]
    simpa using hv
  obtain ⟨P, hull, le, find⟩ := rule _ D.coeval_fixed _ (D.annihilate h0)
  rw [tug_coevaluation] at hull
  have ker : P.baseChange ℂ ≤ LinearMap.ker (b.baseChange ℂ) := by
    apply (hull _).mpr
    filter_upwards [hb] with σ hs
    rw [LinearMap.mem_ker,map_sub,hs,baseChange_emb]
    simp
  have bot : P = ⊥ := by
    by_contra hn
    obtain ⟨y,hy,ne,fy⟩ := find (sep P le) hn
    have hcy := conj_mem_baseChange (changeV (starRingEnd ℂ)) (changeV_emb _) P hy
    have ha0 : a.baseChange ℂ y ≠ 0 := by
      intro e
      apply ne
      exact Rzn.prod_ext (by rw [map_zero]; exact e) (by rw [map_zero]; exact ker hy)
    have h1 := ((prod_F X Y 0).mp (le hcy)).1
    rw [← changeV_baseChange] at h1
    have fx : ∀ᶠ σ in 𝓝 1, X.rhoC σ (a.baseChange ℂ y) = a.baseChange ℂ y := by
      filter_upwards [ha, fy] with σ hσ he
      rw [← hσ, he]
    obtain ⟨z, fz, nz⟩ := h (a.baseChange ℂ y) ((prod_F X Y 0).mp (le hy)).1 h1 ha0 fx
    have fz' : ∀ᶠ σ in 𝓝 1, Z.rhoC σ (j.baseChange ℂ z) = j.baseChange ℂ z := by
      filter_upwards [hj, fz] with σ hσ he
      rw [← hσ, he]
    have e := radical_of_fixed (A := fun σ => Z.rhoC σ) hull D.iso_complex fz' _ hcy
    have bj : b.baseChange ℂ (j.baseChange ℂ z) = z := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have e : b ∘ₗ j = LinearMap.id := by ext; rfl
      rw [e,LinearMap.baseChange_id]; rfl
    have bc : b.baseChange ℂ (changeV (starRingEnd ℂ) y) = 0 := ker hcy
    rw [extended_crossDuality, bj, bc, map_zero, add_zero, ← changeV_baseChange] at e
    exact nz e
  filter_upwards [(hull ⊥).mp (by simp [bot]), ha] with σ he hσ
  have hh := congrArg (a.baseChange ℂ) (sub_eq_zero.mp he)
  rw [hσ, baseChange_emb] at hh
  exact hh

end AbsoluteHodge.Polar
