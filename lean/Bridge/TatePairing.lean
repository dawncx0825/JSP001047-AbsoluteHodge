module
public import Bridge.TateGenerator
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]


open Matrix
open scoped Kronecker
variable {p q : ℕ} {L : Type} [Field L]

def inflate (B : Matrix I J L) : Matrix (I × Unit) (J × Unit) L :=
  Matrix.of fun i j => B i.1 j.1

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem inflate_mul {R : Type} [Fintype R] (A : Matrix I R L) (B : Matrix R J L) :
    inflate A * inflate B = inflate (A * B) := by
  ext i j
  simp [inflate,Matrix.mul_apply,Fintype.sum_prod_type]

theorem inflate_gl (U : GL I L) (u : GL Unit L) :
    (glTens (U,u)).val = u.val () () • inflate U.val := by
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  simp [inflate,glTens_val,mul_comm]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem inflate_surj {B : Matrix I J L} (h : Function.Surjective B.mulVec) :
    Function.Surjective (inflate B).mulVec := by
  intro y
  obtain ⟨x,hx⟩ := h (fun i => y (i,()))
  refine ⟨fun j => x j.1,?_⟩
  funext ⟨i,⟨⟩⟩
  simpa [inflate,mulVec,dotProduct,Fintype.sum_prod_type] using congrFun hx i

theorem transpose_comm (U : GL J L) (V : GL I L) (B : Matrix I J L)
    (e : V.valᵀ * B * U.val = B) :
    (glDual V).val * B = B * U.val := by
  rw [glDual_val]
  conv_lhs =>
    rw [← e,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,Units.mul_inv,
      transpose_one,Matrix.one_mul]

theorem twisted_comm (U : GL J L) (V : GL I L) (u v : GL Unit L) (B : Matrix I J L)
    (e : (v.val () () * u.val () ()) • (V.valᵀ * B * U.val) = B) :
    (glDual (glTens (V,v))).val * inflate B = inflate B * (glTens (U,u)).val := by
  apply transpose_comm
  rw [inflate_gl,inflate_gl,transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul]
  have t : (inflate V.val)ᵀ = inflate V.valᵀ := rfl
  rw [t,inflate_mul,inflate_mul]
  exact congrArg inflate e

theorem at_generic {X : HodgeSystem 2 W I} {Y : HodgeSystem 2 W J}
    (s : W.Mark) (hs : Function.Injective (W.loc s)) (B : Matrix J I ℚ)
    (h : ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc s a) = W.loc s a),
      let r := W.via σ.toRingHom k
      (Y.tr s s r).val * B.map (algebraMap ℚ ℚ_[2]) =
        B.map (algebraMap ℚ ℚ_[2]) * (X.tr s s r).val)
    (x y : W.Mark) (r : W.Route (W.loc x) (W.loc y)) :
    (Y.tr x y r).val * B.map (algebraMap ℚ ℚ_[2]) =
      B.map (algebraMap ℚ ℚ_[2]) * (X.tr x y r).val := by
  let walk (v w : W.Mark) :=
    W.sail ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath v w)).map W.loc)
  let a := ((walk s x).trans r).trans (walk y s)
  have eq {K : Type} [DecidableEq K] [Fintype K] (M : ArithmeticSystem 2 W K) :
      M.tr s s a = M.tr x y r := by
    unfold a
    rw [M.tr_trans _ y,M.tr_trans _ x]
    have w (v w : W.Mark) : M.tr v w (walk v w) = 1 := M.tr_sail ..
    rw [w,w,one_mul,mul_one]
  obtain ⟨σ,k,e⟩ := W.via_full hs hs a
  rw [← eq Y.toArithmeticSystem,← eq X.toArithmeticSystem,← e]
  exact h σ k

def coeff (z : ℤ_[2]ˣ) : ℚ_[2] := z.val

def Paired (X : HodgeSystem 2 W I) (M : HodgeSystem 2 W J) (p q : ℕ) : Prop :=
  ∃ B : Matrix I J ℚ, Function.Surjective B.mulVec ∧
    (∀ s, ((M.tensor (line W q)).fiber s).IsHom
      ((X.tensor (line W p)).dual.fiber s) ((inflate B).map (algebraMap ℚ ℂ))) ∧
    ∀ (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc W.zero a),
      let r := W.via σ.toRingHom k
      let b := B.map (algebraMap ℚ ℚ_[2])
      (X.tr W.zero W.zero r).valᵀ * b * (M.tr W.zero W.zero r).val =
        (coeff ((W.chi 2 r)⁻¹) ^ (p+q)) • b

theorem Paired.dual_sq {X : HodgeSystem 2 W I} {M : HodgeSystem 2 W J}
    (h : Paired X M p q) (inj : Function.Injective W.a) :
    (X.tensor (line W p)).dual.SQ (M.tensor (line W q)) := by
  obtain ⟨B,epi,arch,gal⟩ := h
  have hi : Function.Injective (W.loc W.zero) := by rw [Hall.loc_zero]; exact inj
  suffices ar : ∀ s t r, ((X.tensor (line W p)).dual.tr s t r).val *
        (inflate B).map (algebraMap ℚ ℚ_[2]) =
      (inflate B).map (algebraMap ℚ ℚ_[2]) * ((M.tensor (line W q)).tr s t r).val by
    let f : (M.tensor (line W q)).Map (X.tensor (line W p)).dual := ⟨inflate B,ar,arch⟩
    have hf : f.Epi := inflate_surj epi
    exact hf.sq
  apply at_generic (X := M.tensor (line W q)) (Y := (X.tensor (line W p)).dual) W.zero hi
  intro σ k
  let r := W.via σ.toRingHom k
  let z := W.chi 2 r
  let b := B.map (algebraMap ℚ ℚ_[2])
  refine twisted_comm (M.tr W.zero W.zero r) (X.tr W.zero W.zero r)
    (scalarPadic Unit (z ^ (q:ℤ))) (scalarPadic Unit (z ^ (p:ℤ))) b ?_
  have e : (X.tr W.zero W.zero r).valᵀ * b * (M.tr W.zero W.zero r).val =
      coeff (z⁻¹) ^ (p+q) • b := gal σ k
  rw [e,smul_smul]
  change (coeff (z ^ (p:ℤ)) * coeff (z ^ (q:ℤ)) * coeff (z⁻¹) ^ (p+q)) • b = b
  have inv : coeff z * coeff (z⁻¹) = 1 := by
    rw [coeff,coeff,← PadicInt.coe_mul,Units.mul_inv,PadicInt.coe_one]
  have pow (n : ℕ) : coeff (z ^ (n:ℤ)) = coeff z ^ n := by
    rw [coeff,coeff,zpow_natCast,← PadicInt.coe_pow]
    simp
  rw [pow,pow,← pow_add,← mul_pow,inv,one_pow,one_smul]

#print axioms Paired.dual_sq
end AbsoluteHodge.Bridge.RankTest.Tate
