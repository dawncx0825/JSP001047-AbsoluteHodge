module
public import Bridge.IsolateCertDual

/-! Direct row descent from the table component of MatrixCert. The map
sending a matrix to its left product by (1,v) is defined over ℚ. No choice
of dual certificate or growth bound on the scale is needed for descent. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Filter Topology OAI.NumberTheory.Transcendence
open MumfordTate.Spec PeriodBounds.ArithmeticOrbits
variable {n : Type} [Fintype n] [DecidableEq n] {v : n → ℤ} {k : ℕ → ℝ}
  {Γ : ℕ → Subgroup (GL (Option n) ℚ_[2])}
  {B : Pairing (Option n)} {G : Filtration (Option n)}

def readTable (K : Type) [Field K] (v : n → ℤ) :
    (Option n × Option n → K) →ₗ[K] (K × (n → K)) :=
  (splitMark K).toLinearMap.comp
    ({ toFun := fun m j => ∑ i, m (i,j) * coords K v i
       map_add' := by
         intro m m'
         funext j
         simp [add_mul,Finset.sum_add_distrib]
       map_smul' := by
         intro c m
         funext j
         simp [mul_assoc,mul_add,Finset.mul_sum] } : (Option n × Option n → K) →ₗ[K] (Option n → K))

omit [DecidableEq n] in
theorem readTable_cast (v : n → ℤ) (m : Option n × Option n → ℚ) :
    readTable ℚ_[2] v (fun i => m i) = dyadicRow (readTable ℚ v m) := by
  have hc (i : Option n) : (coords ℚ v i : ℚ_[2]) = coords ℚ_[2] v i := by
    cases i <;> simp [coords]
  change splitMark ℚ_[2] (fun j => ∑ i, (m (i,j) : ℚ_[2]) * coords ℚ_[2] v i) =
    dyadicRow (splitMark ℚ (fun j => ∑ i, m (i,j) * coords ℚ v i))
  have e : (fun j => ∑ i, (m (i,j) : ℚ_[2]) * coords ℚ_[2] v i) =
      fun j => ((∑ i, m (i,j) * coords ℚ v i : ℚ) : ℚ_[2]) := by
    funext j
    simp [hc]
  rw [e]
  rfl

omit [DecidableEq n] in
theorem table_descent (S : Submodule ℚ (Option n × Option n → ℚ)) (v : n → ℤ) :
    rationallyGenerated ((dyad S).map (readTable ℚ_[2] v)) := by
  refine ⟨(readTable ℚ v) '' (S : Set _),?_⟩
  rw [dyad,Submodule.map_span,Set.image_image,Set.image_image]
  simp only [readTable_cast]

theorem table_orbit (Γ : Subgroup (GL (Option n) ℚ_[2])) (v : n → ℤ) :
    (Submodule.span ℚ_[2] (table Γ)).map (readTable ℚ_[2] v) =
      orbitSpace (dualGroup Γ) v := by
  rw [orbitSpace,certSpace,Submodule.map_span,Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    refine ⟨_,⟨_,⟨g⁻¹,Γ.inv_mem hg,rfl⟩,rfl⟩,?_⟩
    rw [coords_mark]
    change splitMark ℚ_[2] (((g⁻¹)⁻¹).valᵀ *ᵥ coords ℚ_[2] v) = _
    rw [inv_inv]
    rfl
  · rintro ⟨_,⟨_,⟨g,hg,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨g⁻¹,Γ.inv_mem hg,rfl⟩,?_⟩
    rw [coords_mark]
    rfl

theorem fixed_rows_from_table (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (h : Bounty atTop k (table ∘ Γ))
    (select : OrbitSelection B G v (dualGroup ∘ Γ))
    (h0 : ∀ᶠ i in atTop, PreservesUnit (Γ i)) :
    ∀ᶠ i in atTop, ∀ g ∈ Γ i, coords ℚ_[2] v ᵥ* g.val = coords ℚ_[2] v := by
  obtain ⟨S,_,hs⟩ := h.rational
  have hr : ∀ᶠ i in atTop, rationallyGenerated (orbitSpace (dualGroup (Γ i)) v) := by
    filter_upwards [hs] with i hi
    rw [← table_orbit]
    exact hi ▸ table_descent (S i) v
  have ht := dyadic_tail_fixed hg h1 (fun i => orbitSpace (dualGroup (Γ i)) v)
    (Eventually.of_forall fun i => orbit_mark _ _) hr select
  filter_upwards [ht,h0] with i hi hun
  intro g hmem
  have hm : contragredient _ (g⁻¹) ∈ dualGroup (Γ i) := ⟨g⁻¹,(Γ i).inv_mem hmem,rfl⟩
  have he := (splitMark ℚ_[2]).injective (show splitMark ℚ_[2]
      ((contragredient _ (g⁻¹)).val *ᵥ coords ℚ_[2] v) = splitMark ℚ_[2] (coords ℚ_[2] v) from
        hi _ (orbit_mem hm v) (normalized_dual hun v _ hm))
  change ((g⁻¹)⁻¹).valᵀ *ᵥ coords ℚ_[2] v = coords ℚ_[2] v at he
  rw [inv_inv] at he
  exact (show coords ℚ_[2] v ᵥ* g.val = g.valᵀ *ᵥ coords ℚ_[2] v from
    funext fun j => dotProduct_comm (coords ℚ_[2] v) (g.val.col j)).trans he

theorem fixed_rows_direct (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (h : MatrixCert atTop k Γ) (select : OrbitSelection B G v (dualGroup ∘ Γ))
    (h0 : ∀ᶠ i in atTop, PreservesUnit (Γ i)) :
    ∀ᶠ i in atTop, ∀ g ∈ Γ i, coords ℚ_[2] v ᵥ* g.val = coords ℚ_[2] v :=
  fixed_rows_from_table hg h1 h.mat select h0

end AbsoluteHodge.Isolate
