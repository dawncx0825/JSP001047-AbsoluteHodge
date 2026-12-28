module
public import Bridge.BasisAdapt
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations

/-! Integral, weight-adapted realization of an extraction with trivial quotient inertia. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {p : ℕ} [Fact p.Prime] {H : Hall} (X : HodgeSystem p H n) (g : GL n ℚ)
local notation "base" => GeneralLinearGroup.map (algebraMap ℚ ℚ_[p])
local notation "betti" => GeneralLinearGroup.map (algebraMap ℚ ℂ)

open PeriodBounds PeriodBounds.SchwarzBounds PeriodBounds.FlagInterpolation
local notation "rat" => Int.castRingHom ℚ
local notation "gl" => GeneralLinearGroup.map (Int.castRingHom ℚ)

variable {X} {Y : HodgeSystem p H m} {R : GL n ℤ}

structure Presentation (Y : HodgeSystem p H m) (X : HodgeSystem p H n)
    (R : GL n ℤ) (k : Type) [DecidableEq k] [Fintype k] where
  Z : HodgeSystem p H k
  f : Z.Map X
  q : Z.Map Y
  hf : f.Mono
  hq : q.Epi
  integral : Z.Integral
  v : k → ℤ
  basis : AdaptedWeight (Z.fiber H.zero) v
  I : GL k ℤ
  wind : f.β * I.val.map rat = R.val.map rat * f.β
  kill : q.β * I.val.map rat = q.β

variable {k : Type} [DecidableEq k] [Fintype k] {i : Matrix n k ℚ} {q : Matrix m k ℚ}

theorem present (a : X.Integral) (h : Y.Unwinds X (gl R) i q) :
    Nonempty (Presentation Y X R k) := by
  obtain ⟨⟨Z,f,b,hf,hb,rfl,rfl⟩,S,hs,ht⟩ := h
  obtain ⟨D,A,B,r,e⟩ := LatticeSplittings.split_mono f.β hf
  obtain ⟨E,v,he⟩ := choose_frame (reframe Z D)
  let C := D * gl E
  let j := (backward Z D).comp (backward (reframe Z D) (gl E))
  let F := f.comp j
  let Q := b.comp j
  let M := A * E.val
  let P := E⁻¹.val * B
  have split : P * M = 1 := by
    unfold P M
    rw [Matrix.mul_assoc,← Matrix.mul_assoc B,r,Matrix.one_mul]
    exact E.inv_val
  have eq : F.β = M.map rat := by
    change f.β * (D.val * E.val.map rat) = (A * E.val).map rat
    rw [← Matrix.mul_assoc,e,Matrix.map_mul]
  have wf : F.β = f.β * C.val := rfl
  have wq : Q.β = b.β * C.val := rfl
  let V := C⁻¹ * S * C
  have c : C.val * V.val = S.val * C.val :=
    congrArg Units.val (show C * V = S * C by simp [V,← mul_assoc])
  have wind : R.val.map rat * F.β = F.β * V.val := by
    rw [wf,← Matrix.mul_assoc,show R.val.map rat * f.β = f.β * S.val from hs,
      Matrix.mul_assoc,Matrix.mul_assoc,c]
  have kill : Q.β * V.val = Q.β := by
    rw [wq,Matrix.mul_assoc,c,← Matrix.mul_assoc,ht]
  rw [eq] at wind
  obtain ⟨I,hi⟩ := invariant_block rat (by intro a b; simp) M P split R V wind
  have iV : I.val.map rat = V.val := congrArg Units.val hi
  refine ⟨⟨_,F,Q,hf.comp ((re_mono _ _).comp (re_mono _ _)),
    hb.comp ((re_epi _ _).comp (re_epi _ _)),inherited F M P split eq a,v,he,I,?_,?_⟩⟩
  · rw [iV,eq,wind]
  · rw [iV,kill]

end AbsoluteHodge.Bridge.OrbitFrame
