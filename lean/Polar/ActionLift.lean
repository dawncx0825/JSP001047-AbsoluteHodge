module
public import Polar.TotalAction
public import Polar.Fubini

/-! Complex-linear operators on smooth cohomology transported along the
period isomorphism. No Galois action on individual complex points is used. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology Common.Analytic

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)
local notation "C" => X.scene (arch b)
local notation "S" => X.pt (arch b)

def smoothAct (σ : GalAbs ℚ) : End ℂ (C).dR.H :=
  let e := LinearEquiv.ofBijective (C).per_linear.map (C).per_bijective
  e.symm.toLinearMap ∘ₗ totalAct X b p σ ∘ₗ e.toLinearMap

theorem per_smoothAct (σ : GalAbs ℚ) (x) :
    (C).per (smoothAct X b p σ x) = totalAct X b p σ ((C).per x) := by
  let e := LinearEquiv.ofBijective (C).per_linear.map (C).per_bijective
  exact e.apply_symm_apply _

theorem graded_smoothAct (σ : GalAbs ℚ) :
    (C).dR.H.Graded (C).dR.H (smoothAct X b p σ) := by
  intro k x hx
  apply (C).per.deg_of₀ (C).per_bijective.injective
  rw [per_smoothAct]
  exact totalAct_deg X b p σ k _ ((C).per.deg₀ hx)

variable {X} {Y : QP R} (i : X ⟶ Y)

theorem smoothAct_L (g : Kahler (C)) (a : (Y.B (arch b) ℂ).slice 2)
    (he : ∀ x : (C).dR.H, (C).per (g.LHom.H x) =
      bCup S ℂ (bPull (i.cont (arch b)) ℂ a.val) ((C).per x))
    (hline : ∀ᶠ σ in 𝓝 1, ∃ c : ℂ, c ≠ 0 ∧ totalAct Y b 0 σ a.val = c • a.val) :
    ∀ᶠ σ in 𝓝 1, ∃ c : ℂ, c ≠ 0 ∧ ∀ x,
      smoothAct X b p σ (g.LHom.H x) = c • g.LHom.H (smoothAct X b p σ x) := by
  filter_upwards [totalAct_cup b p i a hline] with σ h
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c,hc,fun x => (C).per_bijective.injective ?_⟩
  rw [per_smoothAct, he, Stage.per_smul, he, per_smoothAct, hs]

end AbsoluteHodge.Polar
