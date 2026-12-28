module
public import Bridge.CornerCentral
public import Bridge.ReadingLift

/-! The conjugate and ordinary realizations of the special scheme determine
the arithmetic action on the actual central fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Betti Cell Reading
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    [ArtinKit] {i : ℤ}
local notation "S₀" => overMark M W.zero
local notation "F₀" => total A.sweep.I
local notation "c₀" => Sp.pt (A.Q.axis 0)
local notation "idC" => Sp.pt (RingHom.id ℂ)

namespace PencilModel

theorem testClosed_etLift {t : (Sp ℂ).pt ℂ}
    (e : (Sp.map (A.Q.axis 0)).pt t = c₀) (h : (S₀).s.hom.pt t = (S₀).s)
    (x : cohom ℚ (S₀).special i) :
    pullETX (SFT.forget _) 2 i A.testClosed
        (((single (F₀)).bc (Sp.map (A.Q.axis 0))).etLift 2 i e ((singleB c₀ ℚ i (F₀)).symm (pullH ℚ A.toSpecial i x))) =
      A.testSpecial.etLift 2 i h
        ((singleB (S₀).s ℚ i ((S₀).total.closedSub (S₀).specialIdeal)).symm (pullH ℚ (S₀).specialRep i x)) := by
  rw [Along.etLift_apply,Along.etLift_apply,← Cell.BET_pullB,A.testClosed_centralHB_at ℚ i e h]

variable (σ : ℂ ≃+* ℂ)
    (k : ∀ t, σ (A.Q.H.loc A.Q.H.zero t) = A.Q.H.loc A.Q.H.zero t)
    (kw : ∀ t, σ (W.loc W.zero t) = W.loc W.zero t)

theorem centralAction_etLift
    (he : (Sp.map (A.Q.axis 0)).pt (Sp.pt σ.symm.toRingHom) = c₀)
    (x : cohom ℚ (S₀).special i) :
    (A.Q.centralAction σ.toRingHom k).pullET 2 i (A.centralET i x) =
      ((single (F₀)).bc (Sp.map (A.Q.axis 0))).etLift 2 i he ((singleB c₀ ℚ i (F₀)).symm (pullH ℚ A.toSpecial i x)) := by
  have hσ : (Sp.map σ.toRingHom).pt (Sp.pt σ.symm.toRingHom) = idC := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext fun x => σ.symm_apply_apply x)
  have e : Sp.map σ.toRingHom ≫ Sp.map (A.Q.axis 0) = Sp.map (A.Q.axis 0) :=
    (Sp.map_comp ..).symm.trans (congrArg Sp.map (A.Q.center_fixed σ.toRingHom k))
  let y := (singleB c₀ ℚ i (F₀)).symm (pullH ℚ A.toSpecial i x)
  change (A.Q.centralAction σ.toRingHom k).pullET 2 i
    (((single (F₀)).bc (Sp.map (A.Q.axis 0))).etLift 2 i (pt_idC c₀) y) = ((single (F₀)).bc (Sp.map (A.Q.axis 0))).etLift 2 i he y
  refine (Along.pullET_etLift (A.Q.centralAction σ.toRingHom k)
    ((single (F₀)).bc (Sp.map (A.Q.axis 0))) e 2 i hσ (pt_idC c₀) y).trans ?_
  exact congrArg (fun f : Along A.Q.closedFiber (single (F₀)) (Sp.map (A.Q.axis 0)) =>
    f.etLift 2 i he y) (((single (F₀)).isCart_bc (Sp.map (A.Q.axis 0))).lift_comp'
      ((single (F₀)).bc (Sp.map (A.Q.axis 0))) (Sp.map σ.toRingHom) e)

theorem carries_central {I : Type} [Fintype I]
    (x : I → cohom ℚ (S₀).special i) {N : Matrix I I ℚ_[2]}
    (h : Carries (before (q := (W.loc W.zero).toRingHom) kw)
        (afterPt (W.loc W.zero).toRingHom) N
        (fun t => (singleB (S₀).s ℚ i ((S₀).total.closedSub (S₀).specialIdeal)).symm (pullH ℚ (S₀).specialRep i (x t)))) :
    Expresses N
      (fun t => (A.Q.centralAction σ.toRingHom k).pullET 2 i (A.centralET i (x t)))
      (fun t => A.centralET i (x t)) := by
  have he : (Sp.map (A.Q.axis 0)).pt (Sp.pt σ.symm.toRingHom) = c₀ :=
    before (q := A.Q.axis 0) (σ := σ)
      (fun t => DFunLike.congr_fun (A.Q.center_fixed σ.toRingHom k) t)
  have h₀ : (S₀).s.hom.pt (Sp.pt σ.symm.toRingHom) = (S₀).s :=
    before (q := (W.loc W.zero).toRingHom) kw
  have hv (z : cohom ℚ (S₀).special i) :
      pullETX (SFT.forget _) 2 i A.testClosed (A.centralET i z) =
        A.testSpecial.etLift 2 i (pt_idC (S₀).s)
          ((singleB (S₀).s ℚ i ((S₀).total.closedSub (S₀).specialIdeal)).symm (pullH ℚ (S₀).specialRep i z)) :=
    A.testClosed_etLift (pt_idC c₀) (pt_idC (S₀).s) z
  constructor
  intro j
  apply (A.testClosed_ET i 2).injective
  rw [A.centralAction_etLift σ k he (x j),A.testClosed_etLift he h₀ (x j),map_sum]
  simp only [map_smul,hv]
  exact (h A.testSpecial).eq j

#print axioms testClosed_etLift
#print axioms centralAction_etLift
#print axioms carries_central
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
