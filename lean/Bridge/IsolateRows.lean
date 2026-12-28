module
public import Bridge.IsolatePivot
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Complex annihilators of marked integral rows. One finite rational
subfamily is a basis after every characteristic zero extension, even if
the original orbit is infinite. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Submodule Set
variable {n : Type} {κ : Type}

def coords (K : Type) [Field K] (w : n → ℤ) : Option n → K
  | none => 1
  | some i => w i

variable (K : Type) [Field K] [CharZero K]

omit [CharZero K] in
private theorem coords_cast (w : n → ℤ) (i : Option n) :
    (coords ℚ w i : K) = coords K w i := by cases i <;> simp [coords]

private theorem li_coords (a : κ → n → ℤ)
    (h : LinearIndependent ℚ (coords ℚ ∘ a)) :
    LinearIndependent K (coords K ∘ a) := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ K)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective)
  have left (t : ℚ) : p (t:K) = t := LinearMap.congr_fun hp t
  rw [linearIndependent_iff_notMem_span] at h ⊢
  intro i hi
  apply h i
  let I := Set.univ \ ({i} : Set κ)
  let W := Submodule.span ℚ ((coords ℚ ∘ a) '' I)
  have aux {y : Option n → K} (hy : y ∈ Submodule.span K ((coords K ∘ a) '' I)) :
      ∀ t : K, (fun j => p (t * y j)) ∈ W := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l,hl,rfl⟩ := hz
      intro t
      have hh : (fun j => p (t * (coords K ∘ a) l j)) = p t • (coords ℚ ∘ a) l := by
        funext j
        simp only [Function.comp_apply,Pi.smul_apply,← coords_cast K,mul_comm t,
          ← Rat.smul_def,map_smul]
        exact mul_comm _ _
      rw [hh]
      exact W.smul_mem _ (Submodule.subset_span ⟨l,hl,rfl⟩)
    | zero => intro t; simp; exact W.zero_mem
    | add x y _ _ hx hy =>
      intro t
      simp only [Pi.add_apply,mul_add,map_add]; exact W.add_mem (hx t) (hy t)
    | smul c y _ hy =>
      intro t
      simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using hy (t*c)
  have hh := aux hi 1
  simp only [Function.comp_apply,one_mul,← coords_cast K,left] at hh
  exact hh

private theorem span_coords (a : κ → n → ℤ) (w : n → ℤ)
    (h : coords ℚ w ∈ Submodule.span ℚ (Set.range (coords ℚ ∘ a))) :
    coords K w ∈ Submodule.span K (Set.range (coords K ∘ a)) := by
  let W := Submodule.span K (Set.range (coords K ∘ a))
  have aux {y : Option n → ℚ} (hy : y ∈ Submodule.span ℚ (Set.range (coords ℚ ∘ a))) :
      (fun j => (y j : K)) ∈ W := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      simpa only [Function.comp_apply,coords_cast] using
        (show (coords K ∘ a) i ∈ W from Submodule.subset_span (Set.mem_range_self i))
    | zero => simp; exact W.zero_mem
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply,Rat.cast_add]; exact W.add_mem hx hy
    | smul c y _ hy =>
      simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul]; exact W.smul_mem (c:K) hy
  simpa only [coords_cast] using aux h

variable [Fintype n]

def rowFunctional (v : n → ℤ) : (Option n → ℂ) →ₗ[ℂ] ℂ where
  toFun x := coords ℂ v ⬝ᵥ x
  map_add' _ _ := dotProduct_add ..
  map_smul' _ _ := dotProduct_smul ..

def rowKernel (S : Set (n → ℤ)) : Submodule ℂ (Option n → ℂ) :=
  ⨅ w : S, LinearMap.ker (rowFunctional w.val)

theorem mem_rowKernel {S : Set (n → ℤ)} {x : Option n → ℂ} :
    x ∈ rowKernel S ↔ ∀ w ∈ S, coords ℂ w ⬝ᵥ x = 0 := by
  simp [rowKernel,rowFunctional]

theorem rowKernel_le {S : Set (n → ℤ)} {v : n → ℤ} (hv : v ∈ S) :
    rowKernel S ≤ LinearMap.ker (rowFunctional v) :=
  fun _ hx => (mem_rowKernel.mp hx) v hv

theorem rowFunctional_ne (v : n → ℤ) : rowFunctional v ≠ 0 := by
  classical
  intro he
  have h := LinearMap.congr_fun he (Pi.single none 1)
  change coords ℂ v ⬝ᵥ Pi.single none 1 = 0 at h
  simp [dotProduct_single,coords] at h

theorem rowKernel_star (S : Set (n → ℤ)) (x : Option n → ℂ)
    (hx : x ∈ rowKernel S) : star x ∈ rowKernel S := by
  rw [mem_rowKernel] at hx ⊢
  intro w hw
  have hs : star (coords ℂ w) = coords ℂ w := by
    funext i
    cases i <;> simp [coords]
  have hh := congrArg (fun z : ℂ => star z) (hx w hw)
  have hs' (i : Option n) : star (coords ℂ w i) = coords ℂ w i := congrFun hs i
  simp only [dotProduct,star_sum,star_mul,hs',star_zero] at hh
  exact (dotProduct_comm ..).trans hh


/-- The same finite subfamily works over all characteristic zero fields.
It is picked in the original row set, not merely in its span. -/
theorem simultaneous_basis (S : Set (n → ℤ)) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → n → ℤ), (∀ i, a i ∈ S) ∧
      ∀ (K : Type) [Field K] [CharZero K],
        LinearIndependent K (coords K ∘ a) ∧
          Submodule.span K (Set.range (coords K ∘ a)) = Submodule.span K (coords K '' S) := by
  let r : S → Option n → ℚ := fun w => coords ℚ w.val
  obtain ⟨ι,f,_,hf,hl⟩ := exists_linearIndependent' ℚ r
  let a : ι → n → ℤ := fun i => (f i).val
  let : Finite ι := hl.finite
  refine ⟨ι,Fintype.ofFinite ι,a,fun i => (f i).property,?_⟩
  intro K _ _
  refine ⟨li_coords K a hl, le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨a i,(f i).property,rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    apply span_coords K a w
    exact hf.ge (Submodule.subset_span ⟨⟨w,hw⟩,rfl⟩)

private theorem ker_finite_rows (S : Set (n → ℤ)) (a : κ → n → ℤ)
    (ha : ∀ i, a i ∈ S)
    (he : Submodule.span ℂ (Set.range (coords ℂ ∘ a)) = Submodule.span ℂ (coords ℂ '' S)) :
    rowKernel S = LinearMap.ker (Matrix.of (coords ℂ ∘ a)).mulVecLin := by
  ext x
  rw [mem_rowKernel,LinearMap.mem_ker]
  constructor
  · exact fun h => funext fun i => h _ (ha i)
  · intro hx w hw
    have h : coords ℂ w ∈ Submodule.span ℂ (Set.range (coords ℂ ∘ a)) :=
      he.ge (Submodule.subset_span ⟨w,hw,rfl⟩)
    generalize coords ℂ w = y at h ⊢
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact congrFun hx i
    | zero => rw [zero_dotProduct]
    | add u v _ _ hu hv => rw [add_dotProduct,hu,hv,add_zero]
    | smul c u _ hu => rw [smul_dotProduct,hu,smul_zero]

theorem quotient_dim (S : Set (n → ℤ)) :
    finrank ℂ ((Option n → ℂ) ⧸ rowKernel S) = finrank ℚ_[2] (rowSpace S) := by
  obtain ⟨ι,fi,a,ha,h⟩ := simultaneous_basis S
  obtain ⟨hl,hc⟩ := h ℂ
  obtain ⟨hp,hd⟩ := h ℚ_[2]
  let A := Matrix.of (coords ℂ ∘ a)
  let E : (Option n → ℚ_[2]) ≃ₗ[ℚ_[2]] (ℚ_[2] × (n → ℚ_[2])) :=
    LinearEquiv.piOptionEquivProd ℚ_[2] (M := fun _ : Option n => ℚ_[2])
  have hD : (Submodule.span ℚ_[2] (coords ℚ_[2] '' S)).map E.toLinearMap = rowSpace S := by
    rw [Submodule.map_span,Set.image_image]
    rfl
  calc
    _ = A.rank := by
      rw [ker_finite_rows S a ha hc]
      exact A.mulVecLin.quotKerEquivRange.finrank_eq
    _ = Fintype.card ι := by
      rw [Matrix.rank_eq_finrank_span_row]
      exact finrank_span_eq_card hl
    _ = _ := by
      rw [← hD,E.finrank_map_eq,← hd]
      exact (finrank_span_eq_card hp).symm

end AbsoluteHodge.Isolate
