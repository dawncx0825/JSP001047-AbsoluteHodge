module
public import Bridge.ScreenPPSector
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors

/-! Reduce arbitrary angles to a bounded strip. The corresponding change of frame is the integer monodromy to the signed winding power. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP

def spin (z : ℂ) : ℤ := -⌊z.re⌋
def strip (z : ℂ) : ℂ := z + (spin z : ℂ)
lemma strip_im (z : ℂ) : (strip z).im = z.im := by simp [strip]

lemma strip_re (z : ℂ) : (strip z).re ∈ Set.Ico (0 : ℝ) 1 := by
  simp only [strip,spin,Int.cast_neg,Complex.add_re,Complex.neg_re,Complex.intCast_re]
  exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩

lemma q_shift (z : ℂ) (m : ℤ) : q (z + m) = q z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i h => rw [Int.cast_add,Int.cast_one,← add_assoc,q_add_one,h]
  | pred i h =>
    rw [← q_add_one (z + _),add_assoc,Int.cast_sub,Int.cast_one,sub_add_cancel,h]

variable [Digit] {W : Hall} {s : LineSource W} (T : s.C.TangentialMarking)

def inertiaZ : GL s.I ℤ :=
  changeZ s.h.bettiIntegral _ _ (T.loc_step (s.C.exists_good T.cusp W.zero).choose_spec)

theorem inertiaZ_up : GeneralLinearGroup.map (algebraMap ℤ ℚ) (inertiaZ T) =
    T.mon s.V.toArithmeticSystem := changeZ_up _ _ _ _

lemma shifted {x z} (h : s.C.Good x z) (m : ℤ) : s.C.Good x (z + m) := by
  unfold Cage.Good; rw [q_shift]; exact h

lemma spin_loc {x z} (h : s.C.Good x z) (m : ℤ) :
    s.C.W.loc (T.atZ x z) = s.C.W.loc (T.atZ x (z + m)) := by
  apply s.C.pt_ext
  · rw [T.base _ _ h,T.base _ _ (shifted h m)]
  · rw [T.w _ _ h,T.w _ _ (shifted h m),q_shift]

lemma turn_zpow
    {x z} (h : s.C.Good x z) (m : ℤ) :
    changeZ s.h.bettiIntegral _ _ (spin_loc T h m) = (inertiaZ T)^m := by
  let y (n : ℤ) := T.atZ x (z + n)
  let F (n : ℤ) := changeZ s.h.bettiIntegral _ _ (spin_loc T h n)
  have eq (n : ℤ) : F (n+1) = inertiaZ T * F n := by
    have p : s.C.W.loc (y n) = s.C.W.loc (y (n+1)) :=
      (spin_loc T h n).symm.trans (spin_loc T h (n+1))
    have g : changeZ s.h.bettiIntegral (y n) (y (n+1)) p = inertiaZ T := by
      have e : y (n+1) = T.atZ x (z + n + 1) := by
        simp [y,add_assoc]
      revert p
      rw [e]
      intro _
      apply mapZ_injective
      exact (changeZ_up _ _ _ _).trans ((T.mon_shift _ (shifted h n)).symm.trans (inertiaZ_up T).symm)
    exact (changeZ_trans s.h.bettiIntegral _ _ _ (spin_loc T h n) p).trans
      (congrArg (fun r => r * F n) g)
  change F m = _
  induction m using Int.induction_on with
  | zero =>
    have e : y 0 = T.atZ x z := by simp [y]
    have g : ∀ d, changeZ s.h.bettiIntegral (T.atZ x z) (y 0) d = 1 := by
      rw [e]; exact fun _ => changeZ_self _ _
    rw [zpow_zero]
    exact g _
  | succ i ih => rw [eq,ih,add_comm,_root_.zpow_add,zpow_one]
  | pred i ih =>
    apply mul_left_cancel (a := inertiaZ T)
    rw [← eq,sub_add_cancel,ih]
    symm
    exact (congrArg (fun Q => Q * inertiaZ T ^ (-(i:ℤ)-1)) (zpow_one (inertiaZ T)).symm).trans
      ((_root_.zpow_add (inertiaZ T) 1 (-(i:ℤ)-1)).symm.trans (by congr 1; omega))

def winding (z : ℂ) : GL s.I ℤ_[Digit.val] :=
  GeneralLinearGroup.map (Int.castRingHom ℤ_[Digit.val]) ((inertiaZ T) ^ spin z)

lemma spin_frame {x z} (h : s.C.Good x z) (n : ℕ) :
    (s.reel.T n).push (ArithmeticSystem.toDigitRing n (winding T z))
      (s.reel.frame n (T.atZ x z)).toRingHom =
        (s.reel.frame n (T.atZ x (strip z))).toRingHom := by
  have b := turn_frame s.reel s.h.bettiIntegral n _ _ (spin_loc T h (spin z))
  rw [turn_zpow T h] at b
  have e : ArithmeticSystem.toDigitRing n (winding T z) =
      GeneralLinearGroup.map (Int.castRingHom (DigitRing n)) ((inertiaZ T) ^ spin z) := by
    unfold winding
    generalize inertiaZ T ^ spin z = m
    ext i j
    simp [ArithmeticSystem.toDigitRing,GeneralLinearGroup.map_apply]
  rw [e]
  exact b

end AbsoluteHodge.Bridge.Disk.LineSource
