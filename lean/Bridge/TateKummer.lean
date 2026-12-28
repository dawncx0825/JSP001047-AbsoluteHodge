module
public import Bridge.TatePoint
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof
import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter
import OAI.NumberTheory.Transcendence.Arith.Local.Action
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

open Cell Module Matrix MumfordTate Arith.Local
variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
local notation "N" => numberPoint K
local notation "o" => Hall.zero (numberPoint K)

-- Normalize the two lifts on the same complex fiber via the
-- rational Kummer class, as in EtGmProof.EtTate.assemblyStep.
theorem kummer_conj (σ : ℂ ≃+* ℂ) :
    ((cycQ 2 (galCRes σ)).val : ℚ_[2]) • Gm.kummerQ (algebraMap qbar ℂ) 2 =
      Gm.kummerQ (σ.symm.toRingHom.comp (algebraMap qbar ℂ)) 2 := by
  let u := algebraMap qbar ℂ
  have h := Gm.pull_kummerQ (.id qbar) 2 u u 1 (fun _ => rfl)
  rw [map_one,Units.val_one,PadicInt.coe_one,one_smul] at h
  rw [← h]
  refine Gm.pull_kummerQ (.id qbar) 2 _ u (galCRes σ) ?_
  intro x
  change u x = σ.symm (u (galCRes σ x))
  exact (σ.eq_symm_apply).mpr (galCRes_coe σ x).symm

theorem gm_action (m : Marking N Unit (single (Gm K)) 1)
    (A : ArithmeticSystem 2 N Unit)
    (e : m.b o = Gm.hbBasis ((N).seat ((N).loc o)) ℚ)
    (ha : m.DefinesArithmeticTransport A)
    (σ : ℂ ≃+* ℂ) (k : ∀ a, σ ((N).loc o a) = (N).loc o a) :
    A.tr o o ((N).via σ.toRingHom k) =
      scalarPadic Unit ((N).chi 2 ((N).via σ.toRingHom k) ^ (-1:ℤ)) := by
  let := BettiMarkingLaws.holds
  let : ArtinKit := ArtinKit.assembled
  let := PeriodSystems.TateCharacter.Theory.holds
  let f : K →+* ℂ := ((N).loc o).toRingHom
  have here : (Sp.map f).pt (Sp.pt (RingHom.id ℂ)) = (N).seat ((N).loc o) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]; rfl
  have there : (Sp.map f).pt (Sp.pt σ.toRingHom) = (N).seat ((N).loc o) := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (show σ.toRingHom.comp f = f from RingHom.ext k)
  have t := (BettiMarkingLaws.conj ha (Gm.isCart_along f) o o σ.toRingHom k
    here there (fun _ => rfl)).eq ()
  have hne := ((m.b o).formsBasis.map_bc
    ((Gm.isCart_along f).isBC_etLift 2 1 there)).linearIndependent.ne_zero ()
  rw [Fintype.sum_unique, ← show () = (default : Unit) from rfl] at t
  have cyc : cycQ 2 (galCRes σ) = cyclotomicCharacter ℂ 2 σ :=
    cyclotomicCharacter_eq 2 (algebraMap qbar ℂ) _ _ (galCRes_coe σ)
  rw [Hall.chi_via,← cyc,_root_.zpow_neg_one]
  apply Units.ext
  ext i j
  cases i; cases j
  have sca (z : ℤ_[2]ˣ) : (scalarPadic Unit z).val () () = (z.val : ℚ_[2]) := by
    rfl
  rw [sca]
  let z := cycQ 2 (galCRes σ)
  have u : ((z⁻¹).val : ℚ_[2]) = (z.val : ℚ_[2])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← PadicInt.coe_mul,Units.inv_mul,PadicInt.coe_one]
  rw [u]
  apply eq_inv_of_mul_eq_one_right
  apply smul_left_injective ℚ_[2] hne
  beta_reduce
  simp only [Function.comp_apply] at t
  rw [mul_smul,one_smul]
  refine (congrArg (fun v => (z.val : ℚ_[2]) • v) t.symm).trans ?_
  rw [e]
  have e₁ := Gm.etLift_eq_kummerQ (algebraMap qbar ℂ) 2 (Sp.pt (RingHom.id ℂ))
    (by intro; rw [Sp.toRingHom_pt]; rfl) f here
  have e₂ := Gm.etLift_eq_kummerQ (σ.symm.toRingHom.comp (algebraMap qbar ℂ)) 2
    (Sp.pt σ.toRingHom) (by intro x; rw [Sp.toRingHom_pt]; exact σ.apply_symm_apply _) f there
  exact (congrArg (fun v => (z.val : ℚ_[2]) • v) e₁).trans ((kummer_conj σ).trans e₂.symm)

#print axioms gm_action
end AbsoluteHodge.Bridge.RankTest.Tate
