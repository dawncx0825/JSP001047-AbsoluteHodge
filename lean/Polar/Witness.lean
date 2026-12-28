module
public import Polar.ActionLift
public import Polar.WeylOrbit
public import Polar.WeylAction
public import Polar.Primitive
public import Polar.Projective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace

/-! In middle degree only the witness is modified by the Weyl operator.
No rationality theorem for that operator is needed. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology ComplexOrder Common.Analytic

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ)
  (hp : X.Proj) (hd : X.Dim (2*p))
local notation "C" => X.scene (arch b)
local notation "S" => X.pt (arch b)
local notation "m" => (2*(p:ℤ))
local notation "M" => ℂ ⊗[ℚ] DG.slice (Betti S ℚ) m

theorem weyl_witness [CompactSpace (X.space.pt (arch b))]
    (g : Kahler (C))
    (act : ∀ᶠ σ in 𝓝 1, ∃ c : ℂ, c ≠ 0 ∧ ∀ x,
      smoothAct X b p σ (g.LHom.H x) = c • g.LHom.H (smoothAct X b p σ x))
    (y : M) (hy : y ∈ (weightZero X b p).F 0)
    (hcy : changeV (starRingEnd ℂ) y ∈ (weightZero X b p).F 0)
    (hne : y ≠ 0) (hfix : ∀ᶠ σ in 𝓝 1, (weightZero X b p).rhoC σ y = y) :
    ∃ z, (∀ᶠ σ in 𝓝 1, (weightZero X b p).rhoC σ z = z) ∧
      extended ℂ (middleDuality X b p hp hd).form.toLinearMap
        (changeV (starRingEnd ℂ) y) z ≠ 0 := by
  have dim : ∀ t, ((C).cdim t : ℤ) = m := by intro t; rw [hd.cdim]; omega
  obtain ⟨u,e⟩ := (C).per_bijective.surjective
    (inflateN S ℂ m (changeV (starRingEnd ℂ) y)).val
  have ebar : (C).per ((C).dRBar.H u) = (inflateN S ℂ m y).val := by
    rw [Stage.per_dRBar, e]
    erw [← inflate_conj X b p]
    rw [conj_involutive (V := (Betti S ℚ).slice m)
      (changeV (starRingEnd ℂ)) (changeV_emb _) y]
  have du : (C).dR.H.Deg m u := by
    apply (C).per_bijective.injective
    rw [← DG.Hom.part_apply₀, e]
    exact (DG.mem_slice.mp (inflateN S ℂ m _).2).eq
  have dv : (C).dR.H.Deg m ((C).dRBar.H u) := by
    apply (C).per_bijective.injective
    rw [← DG.Hom.part_apply₀, ebar]
    exact (DG.mem_slice.mp (inflateN S ℂ m _).2).eq
  let w := harmonicWeyl g dim ((C).dRBar.H u)
  have dw : (C).dR.H.Deg m w := by
    have h := degree_harmonicWeyl g dim dv
    rwa [show 2*m-m=m by omega] at h
  obtain ⟨z, hz⟩ := (X.inflateN_bijective ℂ (arch b) m).surjective
    ⟨(C).per w, DG.mem_slice.mpr ((C).per.deg₀ dw)⟩
  have ez : (inflateN S ℂ m z).val = (C).per w := congrArg Subtype.val hz
  refine ⟨z, ?_, ?_⟩
  · filter_upwards [act, hfix] with σ ha hs
    obtain ⟨c,hc,hL⟩ := ha
    have eσ : smoothAct X b p σ ((C).dRBar.H u) = (C).dRBar.H u := by
      apply (C).per_bijective.injective
      rw [per_smoothAct, ebar, totalAct_slice]
      exact congrArg (fun a => (inflateN S ℂ m a).val) hs
    have hw : smoothAct X b p σ w = w := by
      dsimp only [w]
      rw [harmonicWeyl_comm_middle g dim (graded_smoothAct X b p σ) hc hL dv, eσ]
    apply (X.inflateN_bijective ℂ (arch b) m).injective
    apply Subtype.ext
    rw [weightZero, ← totalAct_slice, ez, ← per_smoothAct, hw]
  · have un : u ≠ 0 := by
      intro h
      apply hne
      apply (injective_iff_map_eq_zero _).mp (inflateN_injective S ℂ m)
      apply Subtype.ext
      rw [← ebar, h, map_zero, map_zero]
      rfl
    have H := Weyl_trace_pos g dim (fun x => X.trace hp _ ℂ ((C).per x))
      (fun a h => by rw [QP.trace_eq]; exact (C).orientation.classic_per (hd.rdim _) h)
      (p := p) (by rw [← two_mul]; exact du)
      (filtered_period X b p hp _ hcy e) (filtered_period X b p hp _ hy ebar) un
    rw [pd_extended, ez, ← e, X.pd_eq]
    erw [← Stage.per_dRCup]
    exact right_ne_zero_of_mul (ne_of_gt H)

end AbsoluteHodge.Polar
