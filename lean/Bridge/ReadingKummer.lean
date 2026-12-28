module
public import Bridge.ReadingAction
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Reading
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open OAI.NumberTheory.Transcendence Cell Groups MumfordTate Arith.Local
open PeriodRelations.FiniteMeasurement
variable {k : Type} [Field k] {s : k →+* ℂ} {σ : GalC}
    (p : Nat.Primes) (h : ∀ x, σ (s x) = s x) [ArtinKit]
set_option maxHeartbeats 1800000


omit [ArtinKit] in
theorem kummer (σ : GalC) :
    ((cycQ p (galCRes σ)).val : ℚ_[p]) •
      Gm.kummerQ (σ.toRingHom.comp (algebraMap qbar ℂ)) p =
      Gm.kummerQ (algebraMap qbar ℂ) p := by
  let u := algebraMap qbar ℂ
  let v := σ.toRingHom.comp u
  have e := Gm.pull_kummerQ (.id qbar) p v v 1 (fun _ => rfl)
  rw [map_one,Units.val_one,PadicInt.coe_one,one_smul] at e
  rw [← e]
  exact Gm.pull_kummerQ (.id qbar) p u v (galCRes σ) (fun x => (galCRes_coe σ x).symm)

theorem character :
    (action p h).chi = (stdEmb p (cycQ p (galCRes σ)).val)⁻¹ := by
  let b := Gm.hbBasis (Sp.pt s) ℚ
  have r : relay p h b b () () = ((cycQ p (galCRes σ)).val : ℚ_[p])⁻¹ := by
    have t := (expresses p h (Gm.along s) b b).eq ()
    rw [Fintype.sum_unique, ← show () = (default : Unit) from rfl] at t
    have ne := (b.formsBasis.map_bc
      ((Gm.isCart_along s).isBC_etLift p 1 (target s))).linearIndependent.ne_zero ()
    apply eq_inv_of_mul_eq_one_right
    apply smul_left_injective ℚ_[p] ne
    beta_reduce
    rw [mul_smul,← t,one_smul]
    unfold b
    rw [Gm.etLift_eq_kummerQ (σ.toRingHom.comp (algebraMap qbar ℂ)) p
      (Sp.pt σ.symm.toRingHom) (by intro x; rw [Sp.toRingHom_pt]; exact σ.symm_apply_apply _),
      Gm.etLift_eq_kummerQ (algebraMap qbar ℂ) p
      (Sp.pt (RingHom.id ℂ)) (by intro; rw [Sp.toRingHom_pt]; rfl)]
    exact kummer p σ
  rw [BaseGauge.chi, ← Gauge.val_gl, matrix]
  change stdEmb p (relay p h b b () ()) = _
  rw [r,map_inv₀]

#print axioms kummer
#print axioms character
end AbsoluteHodge.Bridge.Affine.Reading

