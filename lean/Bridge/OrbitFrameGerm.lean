module
public import Bridge.OrbitFramePacks

/-! Germwise bounds and zero-weight coordinate conventions. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds.ArithmeticOrbits PeriodBounds.FlagInterpolation
variable {n m : Type} {u : Ultrafilter ℕ} {K : LogScale u} {q : ℕ}

theorem small_germ {R : Type} [Norm R] {M : ℕ → Matrix m n R}
    (hu : (u : Filter ℕ) ≤ atTop) (h : SubpowerNormMatrix atTop K.height M) :
    K.log.All .sub (matrixGerm u M) := by
  intro i j
  exact (K.sub_log (fun a => M a i j)).mpr (fun ε he => (h i j ε he).filter_mono hu)

theorem weight_zero {R : Type} [Zero R] (M : Matrix m n R) : Weighted 0 0 M := by
  intro i j h
  simp at h

theorem tilt_zero [DecidableEq n] (K : LogScale u) : tilt K (0 : n → ℤ) = 1 := by
  have h (j : ℕ) : realD (K.height j) (0 : n → ℤ) = 1 := by simp [realD]
  rw [tilt]
  simp_rw [h,matrixGerm_one]

theorem turn_zero [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (K : LogScale u)
    (M : Matrix m n (UltraGerm u ℂ)) : turn K 0 0 M = M := by
  simp [turn,tilt_zero]

theorem germ_cast (u : Ultrafilter ℕ) (B : ℕ → Matrix (Fin q) n ℤ) :
    (matrixGerm u B).map (glow u) = matrixGerm u (fun j => castB (B j)) := rfl

variable [Fintype n] {B : ℕ → Matrix (Fin q) n ℤ} {G : Filtration n} {π : Proj n q}
    {L : Lift n q} {k : ℕ → ℝ}
theorem Normal.germ_split (h : Normal k B G π L) (u : Ultrafilter ℕ) :
    (matrixGerm u B).map (glow u) * matrixGerm u (fun j => right (B j) L) = 1 := by
  rw [germ_cast,← matrixGerm_mul]
  simp_rw [h.split,matrixGerm_one]

end AbsoluteHodge.Bridge.OrbitFrame
