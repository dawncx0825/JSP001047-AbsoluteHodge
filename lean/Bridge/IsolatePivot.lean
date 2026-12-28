module
public import Bridge.IsolateTests

/-! Normalize quotient coordinates by a maximal minor. This avoids a
hypothesis on the condition numbers of the given quotient matrices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Submodule Filter Topology OAI.NumberTheory.Transcendence.MumfordTate.Spec
variable {n : Type} [Fintype n] [DecidableEq n] {q : ℕ}

omit [DecidableEq n] in
private theorem pivots (M : Matrix (Fin q) n ℂ) (h : Function.Surjective M.mulVec) :
    ∃ a : Fin q → n, IsUnit (M.submatrix id a).det ∧
      ∀ b : Fin q → n, ‖(M.submatrix id b).det‖ ≤ ‖(M.submatrix id a).det‖ := by
  classical
  have hh : Submodule.span ℂ (Set.range M.col) = ⊤ :=
    (Matrix.range_mulVecLin M).symm.trans (LinearMap.range_eq_top.mpr h)
  obtain ⟨ι,f,hi,hf,hl⟩ := exists_linearIndependent' ℂ M.col
  have : Finite ι := Finite.of_injective f hi
  let : Fintype ι := Fintype.ofFinite ι
  have hd : Fintype.card ι = q := by
    rw [← finrank_eq_card_basis (Basis.mk hl (hf.trans hh).ge),finrank_pi,Fintype.card_fin]
  let g := (Fintype.equivFinOfCardEq hd).symm
  let b := f ∘ g
  have hu : IsUnit (M.submatrix id b).det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (M.submatrix id b).mulVecLin
    apply LinearMap.range_eq_top.mp
    rw [Matrix.range_mulVecLin, show (M.submatrix id b).col = (M.col ∘ f) ∘ g from rfl,
      g.surjective.range_comp,hf,hh]
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun c : Fin q → n => ‖(M.submatrix id c).det‖) ⟨b,Finset.mem_univ _⟩
  exact ⟨a,isUnit_iff_ne_zero.mpr (norm_pos_iff.mp
    (lt_of_lt_of_le (norm_pos_iff.mpr hu.ne_zero) (ha b (Finset.mem_univ b)))),
    fun c => ha c (Finset.mem_univ _)⟩

omit [Fintype n] [DecidableEq n] in
private theorem normalized (M : Matrix (Fin q) n ℂ) {a : Fin q → n}
    (ha : IsUnit (M.submatrix id a).det)
    (hm : ∀ b : Fin q → n, ‖(M.submatrix id b).det‖ ≤ ‖(M.submatrix id a).det‖)
    (i : Fin q) (j : n) : ‖((M.submatrix id a)⁻¹ * M) i j‖ ≤ 1 := by
  let D := M.submatrix id a
  have h : D.updateCol i (M.col j) = M.submatrix id (Function.update a i j) := by
    ext u v
    by_cases hv : v = i
    · subst v; simp [Matrix.col]
    · simp [hv,D]
  have he : D⁻¹ = D.det⁻¹ • D.adjugate := by
    rw [Matrix.nonsing_inv_apply _ ha]
    simp [D]
  change ‖(D⁻¹ *ᵥ M.col j) i‖ ≤ 1
  rw [he,smul_mulVec,← cramer_eq_adjugate_mulVec,Pi.smul_apply,smul_eq_mul,cramer_apply,
    h,norm_mul,norm_inv]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr ha.ne_zero)).mpr (by rw [mul_one]; exact hm _)

omit [DecidableEq n] in
private theorem matrix_bound {m : Type} [Fintype m] (M : Matrix m n ℂ)
    (h : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.mulVecLin.toContinuousLinearMap‖ ≤ Fintype.card n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, M i j * x j‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : n, ‖x‖ := Finset.sum_le_sum (fun j _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h i j)).trans (norm_le_pi_norm x j))
    _ = _ := by simp


/-- No bound, choice of basis, or real structure on the output of the
original map is needed. Only its kernel must be stable under conjugation. -/
theorem quotient_chart (f : (n → ℂ) →ₗ[ℂ] (Fin q → ℂ)) (hs : Function.Surjective f)
    (hr : ∀ x, f x = 0 → f (star x) = 0) :
    ∃ (P : Proj n q) (A : Lift n q),
      Function.RightInverse A P ∧ ‖P‖ ≤ Fintype.card n ∧ ‖A‖ ≤ q ∧
      (∀ x, P (star x) = star (P x)) ∧ LinearMap.ker P.toLinearMap = LinearMap.ker f := by
  let M := LinearMap.toMatrix' f
  have hM (x) : M *ᵥ x = f x := LinearMap.toMatrix'_mulVec f x
  obtain ⟨a,ha,hm⟩ := pivots M (fun y => by
    obtain ⟨x,hx⟩ := hs y
    exact ⟨x,(hM x).trans hx⟩)
  let D := M.submatrix id a
  let S : Matrix n (Fin q) ℂ := Matrix.of fun i j => if i = a j then 1 else 0
  let P : Proj n q := (D⁻¹ * M).mulVecLin.toContinuousLinearMap
  let A : Lift n q := S.mulVecLin.toContinuousLinearMap
  have hD : M * S = D := by
    ext i j
    simp [Matrix.mul_apply,S,D]
  have hA : Function.RightInverse A P := by
    intro x
    change (D⁻¹ * M) *ᵥ S *ᵥ x = x
    rw [mulVec_mulVec,Matrix.mul_assoc,hD,Matrix.nonsing_inv_mul D ha,one_mulVec]
  have he (x) : P x = 0 ↔ f x = 0 := by
    change (D⁻¹ * M) *ᵥ x = 0 ↔ _
    rw [← mulVec_mulVec,hM]
    constructor
    · intro h
      have he := congrArg (fun y => D *ᵥ y) h
      simpa only [mulVec_mulVec,Matrix.mul_nonsing_inv D ha,one_mulVec,mulVec_zero] using he
    · intro h
      rw [h,mulVec_zero]
  refine ⟨P,A,hA,matrix_bound _ (normalized M ha hm),?_,?_,?_⟩
  · simpa only [Fintype.card_fin] using matrix_bound S (fun i j => by
      simp only [S,Matrix.of_apply];split <;> simp)
  · intro x
    have hstar (y) : star (A y) = A (star y) := by
      ext i
      change star ((S *ᵥ y) i) = (S *ᵥ star y) i
      simp [mulVec,dotProduct,S,star_sum,mul_comm,apply_ite]
    have hx := (he _).mpr (hr (x - A (P x)) ((he _).mp (by rw [map_sub,hA (P x),sub_self])))
    rwa [star_sub,hstar,map_sub,hA _,sub_eq_zero] at hx
  · ext x
    exact he x


/-- All sequences of real kernels of fixed codimension have a
subsequence admitting bounded coordinates with surjective real limit. -/
theorem kernel_subsequence (W : ℕ → Submodule ℂ (n → ℂ))
    (hd : ∀ k, finrank ℂ ((n → ℂ) ⧸ W k) = q)
    (hr : ∀ k x, x ∈ W k → star x ∈ W k) :
    ∃ (φ : ℕ → ℕ) (π : Proj n q) (P : ℕ → Proj n q), StrictMono φ ∧
      Tendsto P atTop (𝓝 π) ∧ Function.Surjective π ∧ (∀ x, π (star x) = star (π x)) ∧
      ∀ k, Function.Surjective (P k) ∧ LinearMap.ker (P k).toLinearMap = W (φ k) := by
  have aux (k) : ∃ (P : Proj n q) (A : Lift n q),
      Function.RightInverse A P ∧ ‖P‖ ≤ Fintype.card n ∧ ‖A‖ ≤ q ∧
      (∀ x, P (star x) = star (P x)) ∧ LinearMap.ker P.toLinearMap = W k := by
    obtain ⟨T⟩ : Nonempty (((n → ℂ) ⧸ W k) ≃ₗ[ℂ] (Fin q → ℂ)) :=
      FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [hd k,finrank_pi,Fintype.card_fin])
    let f := T.toLinearMap.comp (W k).mkQ
    have he : LinearMap.ker f = W k := by
      ext x
      simp [f]
    rw [← he]
    apply quotient_chart f (T.surjective.comp (W k).mkQ_surjective)
    intro x hx
    rw [← LinearMap.mem_ker,he] at hx ⊢
    exact hr k x hx
  choose P A ha hp hl hr' he using aux
  obtain ⟨φ,π,hφ,hp',hs,hπ⟩ := quotient_subsequence P A ha
    ⟨max (Fintype.card n : ℝ) q,fun k =>
      ⟨(hp k).trans (le_max_left ..),(hl k).trans (le_max_right ..)⟩⟩ hr'
  exact ⟨φ,π,P ∘ φ,hφ,hp',hs,hπ,fun k => ⟨(ha (φ k)).surjective,he (φ k)⟩⟩


/-- The rank contradiction can start with just the annihilators. No
boundedness, coordinates, or convergence of kernels are assumed. The
arithmetic inputs are still required for the same simultaneous selection. -/
theorem tests_from_kernels {B : Pairing n} {G : Filtration n} (hg : B.Pure G)
    {e : (n → ℂ) →ₗ[ℂ] ℂ} (he : e ≠ 0) (h1 : G 1 ≤ LinearMap.ker e)
    (W : ℕ → Submodule ℂ (n → ℂ)) (hd : ∀ k, finrank ℂ ((n → ℂ) ⧸ W k) = q)
    (hr : ∀ k x, x ∈ W k → star x ∈ W k) (hw : ∀ k, W k ≤ LinearMap.ker e)
    (select : ∀ (φ : ℕ → ℕ) (π : Proj n q) (P : ℕ → Proj n q), StrictMono φ →
      Tendsto P atTop (𝓝 π) → Function.Surjective π → (∀ x, π (star x) = star (π x)) →
      (∀ k, Function.Surjective (P k) ∧ LinearMap.ker (P k).toLinearMap = W (φ k)) →
      ∃ m, ∃ T : PacketComparison e G q m,
        ResidueRule B.L G e π P T.R T.η T.err T.quotient) :
    ∃ m, Nonempty (Tests q m) := by
  obtain ⟨φ,π,P,hφ,hp,hs,hπ,hP⟩ := kernel_subsequence W hd hr
  obtain ⟨m,T,hT⟩ := select φ π P hφ hp hs hπ hP
  exact ⟨m,⟨tests_of_residue hg he h1 hp hs hπ (Eventually.of_forall
    fun k => ⟨(hP k).1,(hP k).2.le.trans (hw (φ k))⟩) T hT⟩⟩

end AbsoluteHodge.Isolate
