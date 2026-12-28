module
public import Bridge.OrbitFrameCost

/-! A fixed lift transverse to a moving family of kernels yields small
right inverses. Quantitative transversality controls the inverse of B L by
one integral minor of B, independently of the choice of adapted lift. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Topology Isolate OrbitMinor
open OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
variable {n : Type} [Fintype n] {q : ℕ}

def liftMat (L : Lift n q) : Matrix n (Fin q) ℂ := LinearMap.toMatrix' L.toLinearMap

def coord (B : Matrix (Fin q) n ℤ) (L : Lift n q) := castB B * liftMat L
def right (B : Matrix (Fin q) n ℤ) (L : Lift n q) := liftMat L * (coord B L)⁻¹

theorem coord_apply (B : Matrix (Fin q) n ℤ) (L : Lift n q) (x : Fin q → ℂ) :
    coord B L *ᵥ x = castB B *ᵥ L x := by
  rw [coord,← mulVec_mulVec,liftMat,LinearMap.toMatrix'_mulVec];rfl

theorem right_mul {B : Matrix (Fin q) n ℤ} {L : Lift n q} (hu : IsUnit (coord B L).det) :
    castB B * right B L = 1 := by
  rw [right,← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (coord B L) hu

theorem right_apply {B : Matrix (Fin q) n ℤ} {L : Lift n q} (hu : IsUnit (coord B L).det)
    (x : Fin q → ℂ) : right B L *ᵥ coord B L *ᵥ x = L x := by
  rw [mulVec_mulVec,right,Matrix.mul_assoc,Matrix.nonsing_inv_mul (coord B L) hu,
    Matrix.mul_one,liftMat,LinearMap.toMatrix'_mulVec];rfl

def Transverse {B : Matrix (Fin q) n ℤ} (c : Chart B) (L : Lift n q) (C : ℝ) :=
  ∀ x z, c.P z = 0 → ‖x‖ + ‖z‖ ≤ C * ‖L x + z‖

variable {B : Matrix (Fin q) n ℤ} {L : Lift n q} {c : Chart B} {C : ℝ}

theorem Transverse.unit (h : Transverse c L C) : IsUnit (coord B L).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (coord B L).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply (injective_iff_map_eq_zero _).mp (moving_injective h) x
  rw [mulVecLin_apply,coord_apply] at hx
  exact (c.ker_iff _).mpr hx

variable [DecidableEq n]

theorem Transverse.estimate (h : Transverse c L C) (y : Fin q → ℂ) :
    ‖(coord B L)⁻¹ *ᵥ y‖ ≤ (|C| * q) * ‖c.D⁻¹ *ᵥ y‖ := by
  let x := (coord B L)⁻¹ *ᵥ y
  let u := c.D⁻¹ *ᵥ y
  have hz : c.P (c.A u - L x) = 0 := by
    rw [map_sub,c.section_eq _,sub_eq_zero]
    change c.D⁻¹ *ᵥ y = (c.D⁻¹ * castB B) *ᵥ L ((coord B L)⁻¹ *ᵥ y)
    rw [← mulVec_mulVec,← coord_apply,mulVec_mulVec _ (coord B L),
      Matrix.mul_nonsing_inv (coord B L) h.unit,one_mulVec]
  have ha := h x _ hz
  rw [add_sub_cancel] at ha
  refine (le_add_of_nonneg_right (norm_nonneg _)).trans (ha.trans ?_)
  calc
    _ ≤ |C| * ‖c.A u‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ |C| * (‖c.A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (c.A.le_opNorm _) (abs_nonneg _)
    _ ≤ |C| * (q * ‖u‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right c.bound_A (norm_nonneg _)) (abs_nonneg _)
    _ = _ := (mul_assoc ..).symm

theorem Transverse.entry (h : Transverse c L C) (i a : Fin q) :
    ‖(coord B L)⁻¹ i a‖ ≤ (|C| * q) * ‖c.D⁻¹.col a‖ := by
  have he := h.estimate (Pi.single a 1)
  rw [mulVec_single_one,mulVec_single_one] at he
  exact (norm_le_pi_norm _ i).trans he

variable {k : ℕ → ℝ} {M : ℕ → Matrix (Fin q) n ℤ}

omit [DecidableEq n] in
theorem small_coord (hk : Tendsto k atTop atTop) (hb : SubpowerNormMatrix atTop k M)
    (L : Lift n q) : SubpowerNormMatrix atTop k (fun j => coord (M j) L) :=
  small_mul hk (small_cast hb) (V := fun _ => liftMat L) (fun _ _ => quiet_const hk _)

theorem small_inv (hk : Tendsto k atTop atTop) (hb : SubpowerNormMatrix atTop k M)
    {u : ∀ j, Chart (M j)} (h : ∀ᶠ j in atTop, Transverse (u j) L C) :
    SubpowerNormMatrix atTop k (fun j => (coord (M j) L)⁻¹) := by
  intro i a ε he
  have ht := quiet_mul hk (quiet_const hk (|C| * (q:ℝ)))
    (quiet_col hk (small_minor_inv hk hb u) a)
  filter_upwards [ht ε he,h] with j hj hj'
  exact (hj'.entry i a).trans ((le_abs_self _).trans hj)

omit [DecidableEq n] in
theorem small_right (hk : Tendsto k atTop atTop)
    (hi : SubpowerNormMatrix atTop k (fun j => (coord (M j) L)⁻¹)) :
    SubpowerNormMatrix atTop k (fun j => right (M j) L) :=
  small_mul hk (U := fun _ => liftMat L) (fun _ _ => quiet_const hk _) hi

end AbsoluteHodge.Bridge.OrbitFrame
