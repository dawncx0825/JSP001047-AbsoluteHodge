module
public import Bridge.CurveInvariantWeyl
public import Bridge.CurveInvariantFinite

/-! The integral action of geometric monodromy preserves the Weyl pairing
from a relative projective embedding. -/
@[expose] public noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate Sing Module CategoryTheory AbsoluteHodge.Polar
open scoped Common.Analytic

variable {R : Type} [CommRing R] {A : Type} [TopologicalSpace A]
    {X : QP R} {σ : Param R A} (T : X.Threaded σ) {a : A}

theorem projective_loop (I : Type) [Finite I]
    (t : (QP.ps R I).Threaded σ) (γ : PathQ a a) :
    t.motionQ ℂ γ = ((QP.ps R I).B (σ a) ℂ).id := by
  let w := (QP.ps_proj ℤ I).woven
  let τ := σ.pre (Int.castRingHom R)
  have e : (w.threaded τ).motionQ ℂ γ = t.motionQ ℂ γ := by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
  have eh : γ.push τ.continuous_val = PathQ.refl (τ a) := by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
      apply congrArg PathQ.mk
      ext1; funext x
      exact Subsingleton.elim _ _
  rw [← e,← w.motionQ_push,eh]
  exact w.universal.motionQ_refl ℂ _

local notation "C" => X.scene (σ a)

def drLoop (γ : PathQ a a) : End ℂ (C).dR.H :=
  let e := smoothPeriod X (σ a)
  e.symm.toLinearMap ∘ₗ (T.motionQ_linear ℂ ℂ γ).map ∘ₗ e.toLinearMap

theorem drLoop_per (γ : PathQ a a) (x) :
    (C).per (drLoop T γ x) = T.motionQ ℂ γ ((C).per x) :=
  (smoothPeriod X (σ a)).apply_symm_apply _

theorem drLoop_graded (γ : PathQ a a) :
    (C).dR.H.Graded (C).dR.H (drLoop T γ) := by
  intro k x hx
  apply (C).per.deg_of₀ (C).per_bijective.injective
  rw [drLoop_per]
  exact (T.motionQ ℂ γ).deg₀ ((C).per.deg₀ hx)

theorem drLoop_L {I : Type} [Fintype I] (i : X ⟶ QP.ps R I) [Mono i.hom]
    (γ : PathQ a a) (x) :
    drLoop T γ ((i.hom.fs (σ a)).LHom.H x) =
      (i.hom.fs (σ a)).LHom.H (drLoop T γ x) := by
  obtain ⟨y,hy⟩ := fs_cup (σ a) i
  let t := (QP.ps_proj R I).woven.threaded σ
  apply (C).per_bijective.injective
  rw [drLoop_per,hy,hy,drLoop_per,T.motionQ_bCup]
  have e := T.motionQ_natural t ℂ i γ y.val
  rw [projective_loop I t] at e
  exact congrArg (fun z => bCup _ ℂ z (T.motionQ ℂ γ ((C).per x))) e

variable [CompactSpace (X.space.pt (σ a))] {d : ℕ} (hd : X.Dim d)
    {I : Type} [Fintype I] (i : X ⟶ QP.ps R I) [Mono i.hom]

theorem bettiWeyl_loop (γ : PathQ a a) {n : ℤ} {x} (hx : (X.B (σ a) ℂ).Deg n x) :
    T.motionQ ℂ γ (bettiWeyl X (σ a) (i.hom.fs (σ a)) hd x) =
      bettiWeyl X (σ a) (i.hom.fs (σ a)) hd (T.motionQ ℂ γ x) := by
  let g := i.hom.fs (σ a)
  let dim : ∀ y, ((C).cdim y : ℤ) = d := fun y => by rw [hd.cdim]
  let u := (smoothPeriod X (σ a)).symm x
  have e : (C).per u = x := (smoothPeriod X (σ a)).apply_symm_apply x
  have hw := harmonicWeyl_comm_shift g dim (drLoop_graded T γ) (one_ne_zero (α := ℂ))
    (fun y => (drLoop_L T i γ y).trans (one_smul ℂ _).symm) (smoothPeriod_deg X (σ a) x hx)
  rw [one_zpow,one_smul] at hw
  have he : drLoop T γ u = (smoothPeriod X (σ a)).symm (T.motionQ ℂ γ x) := by
    apply (smoothPeriod X (σ a)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (drLoop_per T γ u).trans (congrArg _ e)
  change T.motionQ ℂ γ ((C).per (harmonicWeyl g dim u)) =
    (C).per (harmonicWeyl g dim ((smoothPeriod X (σ a)).symm (T.motionQ ℂ γ x)))
  rw [← drLoop_per,← he]
  exact congrArg (C).per hw

theorem weylForm_loop (h : X.Proj) (p : ℤ) (γ : PathQ a a)
    {n : ℤ} {x} (hx : (X.B (σ a) ℂ).Deg n x) :
    weylForm X (σ a) p (i.hom.fs (σ a)) h hd (T.motionQ ℂ γ x) (T.motionQ ℂ γ x) =
      weylForm X (σ a) p (i.hom.fs (σ a)) h hd x x := by
  let W := bettiWeyl X (σ a) (i.hom.fs (σ a)) hd
  change (-1:ℂ)^p * X.trace h (σ a) ℂ
    (bCup _ ℂ (T.motionQ ℂ γ x) (W (T.motionQ ℂ γ x))) =
    (-1:ℂ)^p * X.trace h (σ a) ℂ (bCup _ ℂ x (W x))
  have hw : W (T.motionQ ℂ γ x) = T.motionQ ℂ γ (W x) :=
    (bettiWeyl_loop T hd i γ hx).symm
  rw [hw, ← T.motionQ_bCup, QP.trace_eq, QP.trace_eq]
  exact congrArg ((-1:ℂ)^p * ·) (T.classic_motionQ (M := ℂ) hd γ _)

end AbsoluteHodge.Bridge
