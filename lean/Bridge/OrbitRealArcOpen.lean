module
public import Bridge.OrbitRealArcField
import Mathlib.Analysis.Normed.Module.Connected

/-! A principal open through the prescribed smooth member gives a
cofinite domain of the power-pulled arc. Thus every loop can be read at
that very member, after any positive power substitution. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Arc
open Polynomial
open OAI.NumberTheory.Transcendence MumfordTate.M Curves

variable {ι : Type} [Fintype ι] (A B D : Space ι) (b : Bubble ι) (k : ℕ)

def denom : ℂ[X] := (scaled k b.Q).map (algebraMap ℚ ℂ)

omit [Fintype ι] in
theorem eval_denom (z : ℂ) : (denom b k).eval z = aeval (zoom k z) b.Q := by
  rw [denom,eval_map,← aeval_def,scaled,aeval_comp]
  simp [zoom,map_ofNat]

theorem eval_poly {z : ℂ} (hz : regular b k z) (i : Option ι) :
    (poly A B D b k i).eval z = (denom b k).eval z *
      component (curve A B D b k z) i := by
  have h := value (AlgHom.id ℚ ℂ) A B D b k hz i
  have e : aeval z (scaled k b.Q) = aeval (zoom k z) b.Q := by
    rw [scaled,aeval_comp];simp [zoom,map_ofNat]
  rw [e] at h
  rw [eval_denom,mul_comm]
  exact (div_eq_iff hz).mp h

theorem clear_poly (P : MvPolynomial (Option ι) ℂ) :
    ∃ (u : ℕ) (p : ℂ[X]), ∀ z, regular b k z →
      p.eval z = ((denom b k).eval z)^u *
        MvPolynomial.aeval (component (curve A B D b k z)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,C a,fun z _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨r,u,hu⟩ := hp
    obtain ⟨s,v,hv⟩ := hq
    refine ⟨r+s,(denom b k)^s * u + (denom b k)^r * v,fun z hz => ?_⟩
    rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,hu z hz,hv z hz,map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨r,u,hu⟩ := hp
    refine ⟨r+1,u * poly A B D b k i,fun z hz => ?_⟩
    rw [eval_mul,hu z hz,eval_poly A B D b k hz,map_mul,MvPolynomial.aeval_X,pow_succ]
    ring

def Through (D : Space ι) (U : Set (Space ι)) : Prop :=
  ∃ P : MvPolynomial (Option ι) ℂ, MvPolynomial.aeval (component D) P ≠ 0 ∧
    ∀ x, MvPolynomial.aeval (component x) P ≠ 0 → x ∈ U

theorem finite_bad {U : Set (Space ι)} (cut : Through D U) (ok : regular b k 1) (n : ℕ) :
    (good A B D b k U n)ᶜ.Finite := by
  obtain ⟨P,hP,hU⟩ := cut
  obtain ⟨r,p,hp⟩ := clear_poly A B D b k P
  let Q := (denom b k * p).comp (X^n)
  have q1 : Q ≠ 0 := by
    intro e
    have h : Q.eval 1 = 0 := e ▸ eval_zero
    rw [show Q = _ from rfl,eval_comp,eval_pow,eval_X,one_pow,eval_mul,
      hp 1 ok,eval_denom,curve,blend_one] at h
    exact (mul_ne_zero ok (mul_ne_zero (pow_ne_zero r ok) hP)) h
  apply (finite_setOfPred_isRoot q1).subset
  intro z hz
  change Q.eval z = 0
  by_contra ne
  rw [show Q = _ from rfl,eval_comp,eval_pow,eval_X,eval_mul,eval_denom] at ne
  have reg := left_ne_zero_of_mul ne
  apply hz
  refine ⟨reg,hU _ ?_⟩
  exact right_ne_zero_of_mul (hp _ reg ▸ right_ne_zero_of_mul ne)

theorem connected {U : Set (Space ι)} (cut : Through D U) (ok : regular b k 1) (n : ℕ) :
    PathConnectedSpace (good A B D b k U n) := by
  have dim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  have h := Set.Countable.isPathConnected_compl_of_one_lt_rank dim
    (finite_bad A B D b k cut ok n).countable
  rw [compl_compl] at h
  exact isPathConnected_iff_pathConnectedSpace.mp h

def one {U : Set (Space ι)} (cut : Through D U) (ok : regular b k 1) (n : ℕ) :
    good A B D b k U n :=
  ⟨1,by
    obtain ⟨_,hP,hU⟩ := cut
    change regular b k (1^n) ∧ curve A B D b k (1^n) ∈ U
    rw [one_pow,curve,blend_one]
    exact ⟨ok,hU D hP⟩⟩

theorem at_one {U : Set (Space ι)} (cut : Through D U) (ok : regular b k 1) (n : ℕ) :
    (path A B D b k U n (one A B D b k cut ok n)).val = D := by
  change curve A B D b k (1^n) = D
  rw [one_pow,curve,blend_one]

end AbsoluteHodge.Bridge.Disk.Arc
