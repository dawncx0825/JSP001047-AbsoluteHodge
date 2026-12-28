module
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
public import OAI.NumberTheory.Transcendence.Groups.VecDescent
public import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Etale

/-!
Adapted from OpenAI/math 25d68c07, MumfordTate/Padic/{Defs,Closed}.
Retain only the two equivariances and descent of the matrix to BD.
This avoids assuming the comparison is filtered or even a mixed Hodge system.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Arith.Local Deep MumfordTate Matrix
variable {K : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys K m}
variable {p : Nat.Primes} {ι : qbar →+* Qpbar p}

structure EquivariantPeriod (X : Sys K n) : Prop where
  etale : X.Etale
  map_ppD (p : Nat.Primes) (ι) :
    GeneralLinearGroup.map (pEmbed p ι) (X.ppD p ι) = X.pp p ι
  pre (p : Nat.Primes) (ι) (σ : GK K) :
    X.ppD p (ι.comp σ.val.toRingHom) =
      X.ppD p ι * GeneralLinearGroup.map (algebraMap ℚ_[p] _) (X.rhoAdic p σ)
  post (p : Nat.Primes) (ι) (g : GQp p) :
    X.ppD p (g.toRingHom.comp ι) =
      GeneralLinearGroup.map (BD.act g).toRingHom (X.ppD p ι)

namespace EquivariantPeriod
lemma ppD_val (h : X.EquivariantPeriod) (p : Nat.Primes) (ι) :
    (X.ppD p ι).val.map (pEmbed p ι) = (X.pp p ι).val :=
  congrArg Units.val (h.map_ppD p ι)

lemma unit_eq : (RSys.unit K (RI K)).ppD p ι = 1 :=
  ppD_eq _ _ _ (by rw [map_one, unit_pp])

lemma unit : (RSys.unit K (RI K)).EquivariantPeriod := by
  refine ⟨etale_unit, ?_, ?_, ?_⟩
  · intro p ι; rw [unit_eq, unit_pp, map_one]
  · intro p ι σ; rw [unit_eq, unit_eq, unit_rhoAdic, map_one, one_mul]
  · intro p ι g; rw [unit_eq, unit_eq, map_one]

lemma sum_ppD (hx : X.EquivariantPeriod) (hy : Y.EquivariantPeriod) (p ι) :
    (X.sum Y).ppD p ι = glSum (X.ppD p ι, Y.ppD p ι) :=
  ppD_eq _ _ _ (by rw [map_glSum, hx.map_ppD, hy.map_ppD, sum_pp])

lemma sum (hx : X.EquivariantPeriod) (hy : Y.EquivariantPeriod) : (X.sum Y).EquivariantPeriod where
  etale := hx.etale.sum hy.etale
  map_ppD p ι := by rw [hx.sum_ppD hy, map_glSum, hx.map_ppD, hy.map_ppD, sum_pp]
  pre p ι σ := by
    rw [hx.sum_ppD hy, hx.pre, hy.pre, hx.sum_ppD hy, hx.etale.sum_rhoAdic hy.etale, map_glSum,
      ← _root_.map_mul]
    rfl
  post p ι g := by rw [hx.sum_ppD hy, hx.post, hy.post, hx.sum_ppD hy, map_glSum]

lemma tens_ppD (hx : X.EquivariantPeriod) (hy : Y.EquivariantPeriod) (p ι) :
    (X.tens Y).ppD p ι = glTens (X.ppD p ι, Y.ppD p ι) :=
  ppD_eq _ _ _ (by rw [map_glTens, hx.map_ppD, hy.map_ppD, tens_pp])

lemma tens (hx : X.EquivariantPeriod) (hy : Y.EquivariantPeriod) : (X.tens Y).EquivariantPeriod where
  etale := hx.etale.tens hy.etale
  map_ppD p ι := by rw [hx.tens_ppD hy, map_glTens, hx.map_ppD, hy.map_ppD, tens_pp]
  pre p ι σ := by
    rw [hx.tens_ppD hy, hx.pre, hy.pre, hx.tens_ppD hy, hx.etale.tens_rhoAdic hy.etale, map_glTens,
      ← _root_.map_mul]
    rfl
  post p ι g := by rw [hx.tens_ppD hy, hx.post, hy.post, hx.tens_ppD hy, map_glTens]

lemma dual_ppD (hx : X.EquivariantPeriod) (p ι) :
    X.dual.ppD p ι = glDual (X.ppD p ι) :=
  ppD_eq _ _ _ (by rw [map_glDual, hx.map_ppD, dual_pp])

lemma dual (hx : X.EquivariantPeriod) : X.dual.EquivariantPeriod where
  etale := hx.etale.dual
  map_ppD p ι := by rw [hx.dual_ppD, map_glDual, hx.map_ppD, dual_pp]
  pre p ι σ := by
    rw [hx.dual_ppD, hx.pre, hx.dual_ppD, hx.etale.dual_rhoAdic, map_glDual, _root_.map_mul]
  post p ι g := by rw [hx.dual_ppD, hx.post, hx.dual_ppD, map_glDual]
omit [DecidableEq n] [DecidableEq m] [Fintype m] in
private lemma minj_of_map {F : Type} [Field F] (σ : F →+* ℂ) (A : Matrix m n F)
    (h : Function.Injective (A.map σ).mulVec) : Function.Injective A.mulVec :=
  fun _ _ e => vecMap_injective σ <| h (by rw [← vecMap_mulVec, ← vecMap_mulVec, e])
private lemma pp_lift {R : Matrix n n (BD p)}
    (h : R.map (pEmbed p ι) = (X.pp p ι).val) :
    (X.ppD p ι).val = R := by
  have u : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    apply _root_.mt (map_eq_zero (pEmbed p ι)).mpr
    change (pEmbed p ι).mapMatrix R = _ at h
    rw [RingHom.map_det, h]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (X.pp p ι).isUnit).ne_zero
  rw [ppD_eq X p ι (P := u.unit) (Units.ext h)]
  rfl

variable [NumberField K]

lemma mono (hy : Y.EquivariantPeriod) {f : Matrix m n ℂ}
    (hf : X.IsHom Y f) (hi : Function.Injective f.mulVec) : X.EquivariantPeriod := by
  obtain ⟨B,rfl⟩ := isRationalPoint_matrix_iff_range.mp hf.rat
  obtain ⟨D,hD⟩ := isRationalPoint_matrix_iff_range.mp hf.rat_dR
  have hdi : Function.Injective D.mulVecLin := minj_of_map (algebraMap K ℂ) D
    (by rwa [hD, minj_dR])
  obtain ⟨L,hL⟩ := minj_iff_leftInverse (A := D) |>.mp hdi
  have et := Etale.tensorClosed.mono hy.etale hf hi
  -- Lift by an explicit sandwich formula.
  have lm (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
      (L.map (toBD K ι) * (Y.ppD p ι).val * B.map (algebraMap ℚ _)).map (pEmbed p ι)
        = (X.pp p ι).val := by
    have e : pEmbed p ι ∘ toBD K ι = algebraMap K ℂ := funext (pEmbed_toBD K ι)
    rw [Matrix.map_mul, Matrix.map_mul, map_map_rat, hy.ppD_val, Matrix.map_map, e,
      Matrix.mul_assoc, ← hf.pp_comm, ← hD, ← Matrix.mul_assoc, ← Matrix.map_mul, hL,
      Matrix.map_one _ (map_zero _) (_root_.map_one _), Matrix.one_mul]
  have val (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
      (X.ppD p ι).val.map (pEmbed p ι) = (X.pp p ι).val := by rw [pp_lift (lm p ι), lm]

  refine ⟨et,fun p ι => Units.ext (val p ι), ?_, ?_⟩
  · intro p ι σ
    apply Units.ext
    rw [pp_lift (lm p _), toBD_pre, hy.pre, Units.val_mul, Units.val_mul,
      pp_lift (lm p ι)]
    have t := congrArg (fun A => A.map (algebraMap ℚ_[p] (BD p)))
      (hf.rhoAdic_comm et hy.etale p σ)
    rw [Matrix.map_mul, Matrix.map_mul, map_map_rat] at t
    simp only [Matrix.mul_assoc]
    exact congrArg (fun z => L.map (toBD K ι) * ((Y.ppD p ι).val * z)) t.symm
  · intro p ι g
    apply Units.ext
    change _ = (X.ppD p ι).val.map (BD.act g).toRingHom
    have e : (BD.act g).toRingHom ∘ toBD K ι = toBD K (g.toRingHom.comp ι) :=
      funext fun _ => (toBD_post K ι g _).symm
    rw [pp_lift (lm p _), hy.post, pp_lift (lm p ι), Matrix.map_mul, Matrix.map_mul,
      map_map_rat, Matrix.map_map, e]
    rfl

theorem tensorClosed : Pred.TensorClosed (@EquivariantPeriod K) :=
  .of_mono unit
    (fun _ _ _ _ _ _ _ _ => sum)
    (fun _ _ _ _ _ _ _ _ => tens)
    (fun _ _ _ _ => dual)
    (fun _ _ _ _ _ _ _ _ _ h => mono h)

end EquivariantPeriod
end OAI.NumberTheory.Transcendence.Groups.RSys
