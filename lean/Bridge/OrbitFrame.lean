module
public import Bridge.OrbitMinorBasisCert
public import Bridge.IsolatePivot

/-! Real quotient coordinates from a largest archimedean integer minor.
We use the complexification of each map, recording its reality by
commutation with conjugation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Topology Isolate OrbitMinor
variable {n : Type} {q : ℕ}

def castB (B : Matrix (Fin q) n ℤ) := B.map (Int.cast : ℤ → ℂ)

structure Chart (B : Matrix (Fin q) n ℤ) where
  a : Fin q → n
  unit : IsUnit ((castB B).submatrix id a).det
  maximal : ∀ b : Fin q → n,
    ‖((castB B).submatrix id b).det‖ ≤ ‖((castB B).submatrix id a).det‖

theorem choose_chart [Fintype n] {B : Matrix (Fin q) n ℤ} (h : Full B) :
    Nonempty (Chart B) := by
  classical
  obtain ⟨b,hb⟩ := h
  have hd : ((B.submatrix id b).det : ℂ) = ((castB B).submatrix id b).det :=
    (Int.castRingHom ℂ).map_det _
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun c : Fin q → n => ‖((castB B).submatrix id c).det‖) ⟨b,Finset.mem_univ _⟩
  exact ⟨a,isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (lt_of_lt_of_le
    (norm_pos_iff.mpr (hd ▸ Int.cast_ne_zero.mpr hb)) (ha b (Finset.mem_univ b)))),
    fun c => ha c (Finset.mem_univ _)⟩

namespace Chart
variable {B : Matrix (Fin q) n ℤ} (c : Chart B)

def D := (castB B).submatrix id c.a
def normalized := c.D⁻¹ * castB B

theorem det_ge : 1 ≤ ‖c.D.det‖ := by
  have hd : ((B.submatrix id c.a).det : ℂ) = c.D.det := (Int.castRingHom ℂ).map_det _
  have hn : (B.submatrix id c.a).det ≠ 0 := Int.cast_ne_zero.mp (hd.symm ▸ c.unit.ne_zero)
  rw [← hd,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

theorem entry (i : Fin q) (j : n) : ‖c.normalized i j‖ ≤ 1 := by
  have h : c.D.updateCol i ((castB B).col j) =
      (castB B).submatrix id (Function.update c.a i j) := by
    ext u v
    by_cases hv : v = i
    · subst v; simp [Matrix.col]
    · simp [hv,D]
  change ‖(c.D⁻¹ *ᵥ (castB B).col j) i‖ ≤ 1
  rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_mulVec,← cramer_eq_adjugate_mulVec,
    Pi.smul_apply,smul_eq_mul,cramer_apply,h,norm_mul,norm_inv]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr c.unit.ne_zero)).mpr
    (by rw [mul_one]; exact c.maximal _)

variable [Fintype n]
def P : Proj n q := c.normalized.mulVecLin.toContinuousLinearMap

theorem ker_iff (x : n → ℂ) : c.P x = 0 ↔ castB B *ᵥ x = 0 := by
  change (c.D⁻¹ * castB B) *ᵥ x = 0 ↔ _
  rw [← mulVec_mulVec]
  constructor
  · intro h
    have he := congrArg (fun y => c.D *ᵥ y) h
    change c.D *ᵥ c.D⁻¹ *ᵥ castB B *ᵥ x = c.D *ᵥ 0 at he
    rwa [mulVec_mulVec,Matrix.mul_nonsing_inv c.D c.unit,one_mulVec,mulVec_zero] at he
  · intro h
    rw [h,mulVec_zero]

theorem ker : LinearMap.ker c.P.toLinearMap = LinearMap.ker (castB B).mulVecLin :=
  Submodule.ext c.ker_iff

variable [DecidableEq n]
def S : Matrix n (Fin q) ℂ := Matrix.of fun i j => if i = c.a j then 1 else 0
def A : Lift n q := c.S.mulVecLin.toContinuousLinearMap

theorem minor_eq : castB B * c.S = c.D := by
  ext i j
  simp [Matrix.mul_apply,S,D]

theorem section_eq : Function.RightInverse c.A c.P := by
  intro x
  change (c.D⁻¹ * castB B) *ᵥ c.S *ᵥ x = x
  rw [mulVec_mulVec,Matrix.mul_assoc,c.minor_eq,Matrix.nonsing_inv_mul c.D c.unit,one_mulVec]

theorem real (x : n → ℂ) : c.P (star x) = star (c.P x) := by
  have hstar (y) : star (c.A y) = c.A (star y) := by
    ext i
    change star ((c.S *ᵥ y) i) = (c.S *ᵥ star y) i
    simp [mulVec,dotProduct,S,star_sum,mul_comm,apply_ite]
  have hB (v : n → ℂ) : castB B *ᵥ star v = star (castB B *ᵥ v) := by
    ext i
    simp [castB,mulVec,dotProduct,star_sum,mul_comm]
  have hx : c.P (star (x - c.A (c.P x))) = 0 := by
    rw [c.ker_iff,hB,(c.ker_iff _).mp (by rw [map_sub,c.section_eq _,sub_self]),star_zero]
  rwa [star_sub,hstar,map_sub,c.section_eq _,sub_eq_zero] at hx
end Chart

private theorem op_bound [Fintype n] {m : Type} [Fintype m] (M : Matrix m n ℂ)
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

variable [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem Chart.bound {B : Matrix (Fin q) n ℤ} (c : Chart B) :
    ‖c.P‖ ≤ Fintype.card n := op_bound _ c.entry

theorem Chart.bound_A {B : Matrix (Fin q) n ℤ} (c : Chart B) :
    ‖c.A‖ ≤ q := by
  simpa only [Chart.A,Fintype.card_fin] using op_bound c.S (fun i j => by
    simp only [Chart.S,Matrix.of_apply];split <;> simp)

theorem extract (B : ℕ → Matrix (Fin q) n ℤ) (h : ∀ i, Full (B i)) :
    ∃ (φ : ℕ → ℕ) (π : Proj n q) (c : ∀ i, Chart (B (φ i))), StrictMono φ ∧
      Tendsto (fun i => (c i).P) atTop (𝓝 π) ∧ Function.Surjective π ∧
      ∀ x, π (star x) = star (π x) := by
  let C (i : ℕ) := Classical.choice (choose_chart (h i))
  obtain ⟨φ,π,hφ,hp,hs,hr⟩ := quotient_subsequence (fun i => (C i).P)
    (fun i => (C i).A) (fun i => (C i).section_eq)
    ⟨max (Fintype.card n : ℝ) q,fun i => ⟨(C i).bound.trans (le_max_left ..),
      (C i).bound_A.trans (le_max_right ..)⟩⟩ (fun i => (C i).real)
  exact ⟨φ,π,fun i => C (φ i),hφ,hp,hs,hr⟩

end AbsoluteHodge.Bridge.OrbitFrame
