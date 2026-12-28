module
public import Polar.TateSpace
public import Polar.ActionLift

/-! Keep the exact cyclotomic multiplier on an ambient hyperplane,
including when the pullback vanishes. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology Common.Analytic

def chi (σ : GalAbs ℚ) := dy (cycl₂ σ)

theorem chi_ne (σ : GalAbs ℚ) : chi σ ≠ 0 :=
  (map_ne_zero_iff dy dy.injective).mpr (cycl₂_ne_zero σ)

theorem rhoC_twist_apply {V : Type} [AddCommGroup V] [Module ℚ V]
    (Z : Rzn V) (j : ℤ) (σ : GalAbs ℚ) (x) :
    (Z.twist j).rhoC σ x = chi σ ^ j • Z.rhoC σ x := by
  induction x using induction_changeV dy with
  | add => simp [*, smul_add]
  | smul a x ih => rw [map_smul, map_smul, ih, smul_comm]
  | changeV x =>
    rw [rhoC_changeV, twist_ρ, LinearMap.smul_apply, map_smulₛₗ, map_zpow₀, rhoC_changeV]
    rfl

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)
local notation "C" => X.scene (arch b)
local notation "S" => X.pt (arch b)

theorem totalAct_twist (σ : GalAbs ℚ) (x) :
    totalAct X b p σ x = chi σ ^ (p : ℤ) • totalAct X b 0 σ x := by
  obtain ⟨u,rfl⟩ := (X.inflate_bijective ℂ (arch b)).surjective x
  rw [totalAct_inflate, totalAct_inflate, Nat.cast_zero, zero_add, zero_add,
    rhoC_twist_apply, rhoC_twist_apply, zpow_zero, one_smul, map_smul]

theorem smoothAct_twist (σ : GalAbs ℚ) (x) :
    smoothAct X b p σ x = chi σ ^ (p : ℤ) • smoothAct X b 0 σ x := by
  apply (C).per_bijective.injective
  rw [Stage.per_smul, per_smoothAct, per_smoothAct, totalAct_twist]

theorem ps_multiplier {I : Type} [Fintype I] (a : ((QP.ps R I).B (arch b) ℂ).slice 2) :
    ∀ᶠ σ in 𝓝 1, totalAct (QP.ps R I) b 0 σ a.val = (chi σ)⁻¹ • a.val := by
  let Y := QP.ps R I
  obtain ⟨u,rfl⟩ := (Y.inflateN_bijective ℂ (arch b) 2).surjective a
  filter_upwards [ps_tate_complex (ι := I) b 1] with σ hs
  have h : ((Y.realizeN b 2).twist (1:ℕ)).rhoC σ = 1 := by simpa using hs
  apply (eq_inv_smul_iff₀ (chi_ne σ)).mpr
  have e := totalAct_twist Y b 1 σ (inflateN (Y.pt (arch b)) ℂ 2 u).val
  rw [totalAct_slice, h, Nat.cast_one, zpow_one] at e
  exact e.symm

variable {X} {Y : QP R} (i : X ⟶ Y)

theorem totalAct_cup_exact (a : (Y.B (arch b) ℂ).slice 2)
    (hline : ∀ᶠ σ in 𝓝 1, totalAct Y b 0 σ a.val = (chi σ)⁻¹ • a.val) :
    ∀ᶠ σ in 𝓝 (1 : GalAbs ℚ), ∀ x,
      totalAct X b p σ (bCup S ℂ (bPull (i.cont (arch b)) ℂ a.val) x) =
        (chi σ)⁻¹ • bCup S ℂ (bPull (i.cont (arch b)) ℂ a.val) (totalAct X b p σ x) := by
  obtain ⟨z,hz⟩ := (Y.inflate_bijective ℂ (arch b)).surjective a.val
  have h := (X.pair_seat_cup b).twist 0 p
  have ht := (i.hom_seat b).twist 0
  filter_upwards [hline, (pair_galC h).filter_mono (nhds_le_seat b),
    ht.galC.filter_mono (nhds_le_seat b)] with σ he hcup hpull
  intro x
  obtain ⟨u,rfl⟩ := (X.inflate_bijective ℂ (arch b)).surjective x
  rw [← hz, totalAct_inflate, Nat.cast_zero, zero_add] at he
  have E := congrArg (inflate S ℂ)
    (hcup ((bPull (i.cont (arch b)) ℚ).overQ.baseChange ℂ z) u)
  rw [← hpull, inflate_bCup, inflate_bPull, he, ← totalAct_inflate, inflate_bCup,
    inflate_bPull, hz] at E
  rw [(bPull_linear _ ℂ ℂ).map_smul, (bCup_bilinear _ ℂ).smul_left] at E
  rw [totalAct_inflate, zero_add]
  exact E.symm

theorem smoothAct_L_exact (g : Kahler (C)) (a : (Y.B (arch b) ℂ).slice 2)
    (he : ∀ x : (C).dR.H, (C).per (g.LHom.H x) =
      bCup S ℂ (bPull (i.cont (arch b)) ℂ a.val) ((C).per x))
    (hline : ∀ᶠ σ in 𝓝 1, totalAct Y b 0 σ a.val = (chi σ)⁻¹ • a.val) :
    ∀ᶠ σ in 𝓝 1, ∀ x, smoothAct X b p σ (g.LHom.H x) =
      (chi σ)⁻¹ • g.LHom.H (smoothAct X b p σ x) := by
  filter_upwards [totalAct_cup_exact b p i a hline] with σ hs x
  apply (C).per_bijective.injective
  rw [per_smoothAct, he, Stage.per_smul, he, per_smoothAct, hs]

end AbsoluteHodge.Polar
