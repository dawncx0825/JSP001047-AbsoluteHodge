module
public import Bridge.TatePairing
public import Bridge.RelativeModel
public import Bridge.ReadingLift
import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter
import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs

/-! Remove the two equal Tate factors of the middle degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds MarkedSystems GeometricFamilies Groups MumfordTate Arith.Local Cell Betti Reading
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ))
local notation "F₀" => overMark M W.zero
open RankTest RankTest.Tate
variable {H : Hall} {a : ℕ}
    (f : Pass H W) (pt : f.Pointed) (R : HodgeSystem 2 W I)
    (σ : ℂ ≃+* ℂ) (k : ∀ t, σ (H.loc H.zero t) = H.loc H.zero t)
local notation "r₀" => H.via σ.toRingHom k
local notation "P" => ℚ_[2]

include pt k in
theorem pointed_fix (t : W.A) : σ (W.loc W.zero t) = W.loc W.zero t := by
  rw [← show f.lift H.zero = W.zero from pt, f.loc_lift]
  exact k _

theorem pointed_tr :
    (R.pull f).tr H.zero H.zero (r₀) =
      R.tr W.zero W.zero (W.via σ.toRingHom (pointed_fix f pt σ k)) := by
  suffices q : ∀ m : W.Mark, ∀ e : f.pt (H.loc H.zero) = W.loc m, m = W.zero →
      R.tr m m (f.send e e (r₀)) =
        R.tr W.zero W.zero (W.via σ.toRingHom (pointed_fix f pt σ k)) from
    q _ (f.loc_lift H.zero).symm pt
  intro m e hm
  subst m
  exact congrArg (R.tr W.zero W.zero) (f.send_via e e σ.toRingHom k)

theorem twist_matrix (N : GL I P)
    (eq : ((R.pull f).tr H.zero H.zero (r₀)).valᵀ * N.val =
      (((cycQ 2 (galCRes σ)).val : P)⁻¹ ^ (a+a)) • (1 : Matrix I I P)) :
    (((middleTwist R a).pull f).dual.tr H.zero H.zero (r₀)).val =
      ((HodgeSystem.tate 2 H a).tr H.zero H.zero (r₀)).val () () • inflate N.val := by
  let := PeriodSystems.TateCharacter.Theory.holds
  let z := H.chi 2 (r₀)
  let V := (R.pull f).tr H.zero H.zero (r₀)
  let u := scalarPadic Unit (z ^ (a:ℤ))
  have cyc : cycQ 2 (galCRes σ) = z :=
    (cyclotomicCharacter_eq 2 (algebraMap qbar ℂ) _ _ (galCRes_coe σ)).trans
      (H.chi_via 2 σ k).symm
  have inv : RankTest.Tate.coeff z * (RankTest.Tate.coeff z)⁻¹ = 1 := by
    have w : RankTest.Tate.coeff z * RankTest.Tate.coeff (z⁻¹) = 1 := by
      rw [RankTest.Tate.coeff,RankTest.Tate.coeff,← PadicInt.coe_mul,Units.mul_inv,PadicInt.coe_one]
    exact mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one w)
  have pow : RankTest.Tate.coeff (z ^ (a:ℤ)) = RankTest.Tate.coeff z ^ a := by
    rw [RankTest.Tate.coeff,RankTest.Tate.coeff,zpow_natCast,← PadicInt.coe_pow];simp
  have iden : inflate (1 : Matrix I I P) = 1 := by
    ext ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩;simp [inflate,Matrix.one_apply]
  have h := twisted_comm N V u u (1 : Matrix I I P) (by
    rw [cyc] at eq
    change (RankTest.Tate.coeff (z ^ (a:ℤ)) * RankTest.Tate.coeff (z ^ (a:ℤ))) • (V.valᵀ * 1 * N.val) = 1
    rw [Matrix.mul_one,eq,smul_smul]
    change (RankTest.Tate.coeff (z ^ (a:ℤ)) * RankTest.Tate.coeff (z ^ (a:ℤ)) * (RankTest.Tate.coeff z)⁻¹ ^ (a+a)) • (1 : Matrix I I P) = 1
    rw [pow,← pow_add,← mul_pow,inv,one_pow,one_smul])
  rw [iden,Matrix.mul_one,Matrix.one_mul,inflate_gl N u] at h
  rw [middleTwist,HodgeSystem.pull_tensor,HodgeSystem.tate,HodgeSystem.pull_powers]
  exact h

#print axioms pointed_tr
#print axioms twist_matrix
end AbsoluteHodge.Bridge.Affine.Pencil
