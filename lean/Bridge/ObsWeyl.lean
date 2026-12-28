module
public import Bridge.ObsAxis

/-! One common complex multiplier for every entry of the Weyl form on
a fixed degree, under every field automorphism. -/
@[expose] public noncomputable section
set_option maxHeartbeats 820000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing VK CategoryTheory
open Module AbsoluteHodge.Polar AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic

variable {R : Type} [CommRing R] {I : Type} [Fintype I] {Y : QP R}
    (h : Y.Proj) {d : ℕ} (hd : Y.Dim d) (i : Y ⟶ QP.ps R I) [Mono i.hom]
    (s : R →+* ℂ) [CompactSpace (Y.space.pt s)] (τ : ℂ ≃+* ℂ)
local notation "C" => Y.scene s
local notation "g" => i.hom.fs s

omit [CompactSpace (Y.space.pt s)] in
theorem semi_L (A : (C).dR.H →ₛₗ[τ.toRingHom] (C).dR.H)
    (he : ∀ u, (C).per (A u) = bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom ((C).per u)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ u, A ((g).LHom.H u) = a • (g).LHom.H (A u) := by
  obtain ⟨v,hv⟩ := fs_cup s i
  obtain ⟨a,ha,ev⟩ := ps_scale s τ v
  refine ⟨a,ha,fun u => (C).per_bijective.injective ?_⟩
  rw [he,(C).per_linear.map_smul,hv,hv,he,bCoeff_bCup,← bPull_bCoeff,ev,
    (bPull_linear _ ℂ ℂ).map_smul,(bCup_bilinear _ ℂ).smul_left]

theorem weyl_scale (p k : ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (x y : Y.B s ℂ), (Y.B s ℂ).Deg k y →
      τ (weylForm Y s p (g) h hd x y) = c *
        weylForm Y s p (g) h hd
          (bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom x)
          (bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom y) := by
  let dim : ∀ z, ((C).cdim z : ℤ) = d := fun z => by rw [hd.cdim]
  obtain ⟨A,hA,gr,he⟩ := period_coeff τ Y s
  obtain ⟨a,ha,hc⟩ := semi_L i s τ A he
  let c := a ^ ((d:ℤ)-k)
  let b := bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom
  refine ⟨c,zpow_ne_zero _ ha,fun x y hy => ?_⟩
  have hw : b (bettiWeyl Y s (g) hd y) = c • bettiWeyl Y s (g) hd (b y) := by
    let v := (smoothPeriod Y s).symm y
    have ev : (C).per v = y := (smoothPeriod Y s).apply_symm_apply y
    have ea : A v = (smoothPeriod Y s).symm (b y) := by
      apply (smoothPeriod Y s).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (he v).trans (congrArg b ev)
    have hw := semi_harmonic τ Y s (g) dim A hA gr ha hc (smoothPeriod_deg Y s y hy)
    change b ((C).per (harmonicWeyl (g) dim v)) = _
    change A (harmonicWeyl _ dim v) = c • harmonicWeyl _ dim (A v) at hw
    rw [← he,hw,(C).per_linear.map_smul,ea]
    rfl
  change τ ((-1:ℂ)^p * Y.pd h s ℂ x (bettiWeyl Y s (g) hd y)) =
    c * ((-1:ℂ)^p * Y.pd h s ℂ (b x) (bettiWeyl Y s (g) hd (b y)))
  have et := Y.pd_coeff h s τ.toRingHom x (bettiWeyl Y s (g) hd y)
  change Y.pd h s ℂ (b x) (b (bettiWeyl Y s (g) hd y)) = τ _ at et
  rw [map_mul,map_zpow₀,map_neg,map_one,← et,hw,map_smul,smul_eq_mul,mul_left_comm]

end AbsoluteHodge.Bridge.ObsGeom
