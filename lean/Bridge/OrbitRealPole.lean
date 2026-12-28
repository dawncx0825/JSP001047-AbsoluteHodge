module
public import Bridge.OrbitRealBubble

/-! Put the boundary section at the measuring cusp. After clearing
the denominator the leading pair of sections is -b, g, up to one
scalar unit. The ordinary member at 1 is unchanged. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Arc
open Filter Topology Polynomial
open OAI.NumberTheory.Transcendence MumfordTate.M Curves

variable {σ : Type} (b : Bubble σ) (k : ℕ)

/-- Taylor data as exact identities, so they also work after base change. -/
structure BoundaryJet (c : Bubble σ) where
  q : ℚ[X]
  s : σ → ℚ[X]
  t : ℚ[X]
  unit : q.eval 0 ≠ 0
  Q : c.Q = X * q
  P (i) : c.P i = X^2 * s i
  R : c.R = q + X^2 * t

def pole : Bubble σ where
  Q := X * (4 * scaled k b.Q)
  P i := X^2 * (2 * (X - 1) * scaled k (b.P i))
  R := 4 * scaled k b.Q + X^2 * ((3*X-7) * scaled k b.Q + 2 * (X - 1) * scaled k b.R)

def jet (h : aeval (zoom k 0) b.Q ≠ 0) : BoundaryJet (pole b k) where
  q := 4 * scaled k b.Q
  s i := 2 * (X - 1) * scaled k (b.P i)
  t := (3*X-7) * scaled k b.Q + 2 * (X - 1) * scaled k b.R
  Q := rfl
  P _ := rfl
  R := rfl
  unit := by
    rw [eval_mul]
    apply mul_ne_zero (show eval 0 (4:ℚ[X]) ≠ 0 by norm_num)
    rw [← scaled_eval] at h
    intro he
    apply h
    rw [← map_zero (algebraMap ℚ ℂ),aeval_algebraMap_apply]
    exact congrArg _ he

/-- A continuous extension of the denominator on the half-plane Re z ≥ 1. -/
def stretch (z : ℂ) : ℂ := z + (max (1-z.re) 0 : ℝ)

theorem stretch_ne (z : ℂ) : stretch z ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [stretch,Complex.add_re,Complex.ofReal_re,Complex.zero_re] at this
  linarith [le_max_left (1-z.re) 0]

def neck : C(ℂ × Space σ,Space σ) :=
  ⟨fun u => (u.1*(u.1-1)/2) • u.2 + (0,(4 + u.1^2 * (3*u.1-7)) / (4 * stretch u.1)),
    by
      have hc : Continuous stretch := by unfold stretch;fun_prop
      have hn (u : ℂ × Space σ) : 4 * stretch u.1 ≠ 0 :=
        mul_ne_zero (by norm_num) (stretch_ne _)
      fun_prop (disch := exact hn _)⟩

theorem neck_two (y : Space σ) : neck (2,y) = y := by
  norm_num [neck]

set_option maxHeartbeats 500000 in
theorem pole_eval {z : ℂ} (hz : 1 ≤ z.re) (h : aeval (zoom k z) b.Q ≠ 0) :
    aeval z (pole b k).Q ≠ 0 ∧ (pole b k).val z = neck (z,b.val (zoom k z)) := by
  have ne : z ≠ 0 := fun e => by norm_num [e] at hz
  have hs : stretch z = z := by simp [stretch,max_eq_right (sub_nonpos.mpr hz)]
  constructor
  · simp only [pole,map_mul,map_ofNat,aeval_X,scaled_eval]
    exact mul_ne_zero ne (mul_ne_zero (by norm_num) h)
  apply Prod.ext
  · funext i
    simp only [Bubble.val,pole,map_mul,map_ofNat,map_sub,map_one,map_pow,aeval_X,scaled_eval,
      neck,ContinuousMap.coe_mk,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,
      smul_eq_mul,add_zero]
    field_simp
    ring
  · simp only [Bubble.val,pole,map_mul,map_ofNat,map_add,map_sub,map_one,map_pow,aeval_X,scaled_eval,
      neck,ContinuousMap.coe_mk,Prod.snd_add,Prod.smul_snd,smul_eq_mul,hs]
    field_simp
    ring

theorem pole_one (h : aeval (zoom k 1) b.Q ≠ 0) :
    aeval (1:ℂ) (pole b k).Q ≠ 0 ∧ (pole b k).val 1 = 0 := by
  obtain ⟨n,e⟩ := pole_eval b k (z := 1) (by simp) h
  exact ⟨n,e.trans (by norm_num [neck])⟩

end AbsoluteHodge.Bridge.Disk.Arc
