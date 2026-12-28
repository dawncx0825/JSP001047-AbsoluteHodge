module
public import Polar.ActionLift
public import Polar.WeylOrbit
public import Polar.WeylAction
public import Polar.Primitive
public import Polar.Projective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace

public import Polar.TateScale
public import Polar.Complementary
public import Polar.WeylShift
public import Polar.CrossOrbit
public import Polar.ProductHodge

/-! Weyl sends a fixed class of twist p to a fixed witness of twist q.
The exponent q - (p+q-2p) - p vanishes. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology ComplexOrder Common.Analytic

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p q : ℕ)
  (hp : X.Proj) (hd : X.Dim (p+q))
local notation "C" => X.scene (arch b)
local notation "S" => X.pt (arch b)
local notation "m" => (2*(p:ℤ))
local notation "M" => ℂ ⊗[ℚ] DG.slice (Betti S ℚ) m

include hd in
theorem cross_witness [CompactSpace (X.space.pt (arch b))]
    (g : Kahler (C))
    (act : ∀ᶠ σ in 𝓝 1, ∀ x,
      smoothAct X b 0 σ (g.LHom.H x) = (chi σ)⁻¹ • g.LHom.H (smoothAct X b 0 σ x))
    (y : M) (hy : y ∈ (weightZero X b p).F 0)
    (hcy : changeV (starRingEnd ℂ) y ∈ (weightZero X b p).F 0)
    (hne : y ≠ 0) (hfix : ∀ᶠ σ in 𝓝 1, (weightZero X b p).rhoC σ y = y) :
    ∃ z, (∀ᶠ σ in 𝓝 1, (weightZero X b q).rhoC σ z = z) ∧
      extendedCross ℂ (complementary X b p q hp)
        (changeV (starRingEnd ℂ) y) z ≠ 0 := by
  have dim : ∀ t, ((C).cdim t : ℤ) = (p:ℤ)+q := by intro t; rw [hd.cdim]; omega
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
  have dw : (C).dR.H.Deg (2*(q:ℤ)) w := by
    have h := degree_harmonicWeyl g dim dv
    rwa [show 2*((p:ℤ)+q)-m=2*(q:ℤ) by omega] at h
  obtain ⟨z, hz⟩ := (X.inflateN_bijective ℂ (arch b) (2*(q:ℤ))).surjective
    ⟨(C).per w, DG.mem_slice.mpr ((C).per.deg₀ dw)⟩
  have ez : (inflateN S ℂ (2*(q:ℤ)) z).val = (C).per w := congrArg Subtype.val hz
  refine ⟨z, ?_, ?_⟩
  · filter_upwards [act, hfix] with σ hL hs
    have eσ : smoothAct X b p σ ((C).dRBar.H u) = (C).dRBar.H u := by
      apply (C).per_bijective.injective
      rw [per_smoothAct, ebar, totalAct_slice]
      exact congrArg (fun a => (inflateN S ℂ m a).val) hs
    have hn := chi_ne σ
    rw [smoothAct_twist] at eσ
    have ev := (eq_inv_smul_iff₀ (zpow_ne_zero (p:ℤ) hn)).mpr eσ
    have hw : smoothAct X b q σ w = w := by
      dsimp only [w]
      rw [smoothAct_twist, harmonicWeyl_comm_shift g dim (graded_smoothAct X b 0 σ)
        (inv_ne_zero hn) hL dv, ev, map_smul, smul_smul, smul_smul, inv_zpow,
        ← zpow_neg, ← zpow_neg, ← zpow_add₀ hn, ← zpow_add₀ hn,
        show (q:ℤ) + -((p:ℤ)+q-2*p) + -(p:ℤ) = 0 by omega, zpow_zero, one_smul]
    apply (X.inflateN_bijective ℂ (arch b) (2*(q:ℤ))).injective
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
    rw [extendedCross_complementary, ez, ← e, X.pd_eq]
    erw [← Stage.per_dRCup]
    exact right_ne_zero_of_mul (ne_of_gt H)


include hp hd in
theorem all_degree_local
    (rule : Contractions ((weightZero X b p).prod (weightZero X b q)))
    (v : (Betti S ℚ).slice m) (hv : emb ℂ v ∈ (X.realizeN b m).F p) :
    ∀ᶠ σ in 𝓝 1, (weightZero X b p).rhoC σ (emb ℂ v) = emb ℂ v := by
  have := hp
  let := complementary_perfect X b p q hp hd
  obtain ⟨I, hI, i, _, g, a, he⟩ := exists_fs_cup X hp b
  exact cross_fixed (nhds_le_seat b) (complementary X b p q hp)
    (complementary_pair X b p q hp hd) rule (disjoint_weightZero_prod X b p q hp)
    (cross_witness X b p q hp hd g (smoothAct_L_exact b 0 i g a he (ps_multiplier b a)))
    v (hodge_weightZero X b p hv)

end AbsoluteHodge.Polar
