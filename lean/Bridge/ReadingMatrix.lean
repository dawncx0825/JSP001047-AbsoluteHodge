module
public import Bridge.ReadingKummer

/-! The pairing of ordinary and compactly supported cohomology in
rational Betti bases, with the same action on every cell. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Reading
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open OAI.NumberTheory.Transcendence Cell Groups MumfordTate Arith.Local
open PeriodRelations.FiniteMeasurement
variable {k : Type} [Field k] {s : k →+* ℂ} {σ : GalC}
    (p : Nat.Primes) (h : ∀ x, σ (s x) = s x) [ArtinKit]
set_option maxHeartbeats 1800000

open Betti SFT
variable {i l : ℤ} {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

theorem expand_any (u : Gauge s) {V : Cell (SchFT k)} (a : V.BBasis s i I) (j : I) :
    u.actB V i (V.castB (Sp.pt s) i ℚ ℂ (a j)) =
      ∑ v, (u.gl V i a).val v j • V.castB (Sp.pt s) i ℚ ℂ (a v) := by
  let c := V.castBasis (Sp.pt s) i ℚ ℂ a
  rw [Gauge.val_gl,← BaseGauge.matrix_actB]
  simp only [LinearMap.toMatrix_apply,← V.castBasis_apply (Sp.pt s) i ℚ ℂ a]
  exact (c.sum_repr (u.actB V i (c j))).symm

theorem expand {V : Cell (SchFT k)} (a : V.BBasis s i I) (u : I) :
    (action p h).actB V i (V.castB (Sp.pt s) i ℚ ℂ (a u)) =
      ∑ v, (signal p h a a).val v u • V.castB (Sp.pt s) i ℚ ℂ (a v) := by
  rw [← matrix p h a]
  exact expand_any (action p h) a u

variable [AnRegular] [Poincare] [KunB] {D X U : SchFT k}
    {b : D ⟶ X} {j : U ⟶ X} {d : ℕ}

theorem pairing (P : PDPair b j d) (e : i+l=2*d)
    (a : (single U).BBasis s i I) (c : (Cell.pair b).BBasis s l J)
    (B : Matrix I J ℚ)
    (read : ∀ r t, dualPairB (Sp.pt s) ℚ b j d e (a r) (c t) = B r t) :
    let M := B.map (algebraMap ℚ ℂ)
    (signal p h a a).valᵀ * M * (signal p h c c).val =
      ((stdEmb p (cycQ p (galCRes σ)).val)⁻¹ ^ d) • M := by
  dsimp only
  ext r t
  have eq := BaseGauge.dualPairB_actB (action p h).chi_ne_zero P e
    ((single U).castB (Sp.pt s) i ℚ ℂ (a r)) ((Cell.pair b).castB (Sp.pt s) l ℚ ℂ (c t))
  rw [expand p h,expand p h,character p h] at eq
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    dualPairB_castB (Sp.pt s) ℚ P ℂ e,read] at eq
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,transpose_apply,Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_comm,mul_left_comm] at eq ⊢
  rw [Finset.sum_comm]
  exact eq

#print axioms expand
#print axioms pairing
end AbsoluteHodge.Bridge.Affine.Reading

