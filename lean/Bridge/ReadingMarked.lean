module
public import Bridge.ReadingPD
public import Bridge.ReadingTwist
public import Bridge.ReadingEdge
import OAI.NumberTheory.Transcendence.Geo.Betti.KunBProof
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

/-! Compute the matrix on the central columns from the actual arithmetic
marking of the open variety. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds MarkedSystems GeometricFamilies Cell Betti Reading
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (M : AffineCompactification W.A) (b : Marking W I (single M.U) i)
    (e : i = (M.d : ℤ))
local notation "F₀" => overMark M W.zero
open Groups RankTest RankTest.Tate
attribute [local instance] ArtinKit.assembled KunB.assemblyStep
set_option synthInstance.maxHeartbeats 350000
local notation "P" => ℚ_[2]

theorem open_carries (R : HodgeSystem 2 W I) (hr : b.DefinesRail R)
    (σ : ℂ ≃+* ℂ) (kw : ∀ t, σ (W.loc W.zero t) = W.loc W.zero t) :
    Carries (before (q := (W.loc W.zero).toRingHom) (σ := σ) kw) (afterPt (W.loc W.zero).toRingHom)
      (R.tr W.zero W.zero (W.via σ.toRingHom kw)).val (b.b W.zero) := by
  let := BettiMarkingLaws.holds
  apply Carries.test
  exact BettiMarkingLaws.conj hr.toDefinesArithmeticTransport
    ((single M.U).isCart_bc (Sp.map (W.loc W.zero).toRingHom)) W.zero W.zero σ.toRingHom kw
    (before (q := (W.loc W.zero).toRingHom) (σ := σ) kw) (afterPt (W.loc W.zero).toRingHom) (fun t => σ.apply_symm_apply t)

theorem marked_central {a : ℕ} (ha : 2*(a:ℤ) = (M.d:ℤ))
    (R : HodgeSystem 2 W I) (hr : b.DefinesRail R) (A : PencilModel W M a)
    (σ : ℂ ≃+* ℂ) (k : ∀ t, σ (A.Q.H.loc A.Q.H.zero t) = A.Q.H.loc A.Q.H.zero t) :
    let r := A.Q.H.via σ.toRingHom k
    let kw := pointed_fix A.route A.pointed σ k
    ∃ N : GL I P, Carries (before (q := (W.loc W.zero).toRingHom) (σ := σ) kw) (afterPt (W.loc W.zero).toRingHom) N.val
        (fun t => (singleB (F₀).s ℚ i _).symm (pullH ℚ (F₀).specialRep i
          (columns M b e W.zero (Pi.single t 1)))) ∧
      (((middleTwist R a).pull A.route).dual.tr A.Q.H.zero A.Q.H.zero r).val =
        ((HodgeSystem.tate 2 A.Q.H a).tr A.Q.H.zero A.Q.H.zero r).val () () • inflate N.val := by
  let kw := pointed_fix A.route A.pointed σ k
  obtain ⟨N,hN⟩ := Carries.exists_matrix (before (q := (W.loc W.zero).toRingHom) (σ := σ) kw)
    (afterPt (W.loc W.zero).toRingHom) 2 (edgeBasis M b e).formsBasis
  refine ⟨N,to_central M b e hN,twist_matrix A.route R σ k N ?_⟩
  have il : i+i = 2*(M.d:ℤ) := by omega
  have h := marked_pair ⟨2,Fact.out⟩ (q := (W.loc W.zero).toRingHom) (σ := σ) kw (marked_open_pair M)
    il (b.b W.zero) (edgeBasis M b e) (edge_pair M b e il) (open_carries M b R hr σ kw) hN
  rw [pointed_tr A.route A.pointed R σ k]
  have hd : M.d = a+a := by omega
  rw [hd] at h
  exact h

#print axioms open_carries
#print axioms marked_central
end AbsoluteHodge.Bridge.Affine.Pencil
