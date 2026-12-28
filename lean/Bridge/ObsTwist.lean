module
public import Bridge.ObsScale

/-! Betti coefficient automorphisms as semilinear maps on smooth cohomology. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing VK CategoryTheory
open Module AbsoluteHodge.Polar AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic

variable {S : Type} [TopologicalSpace S] (τ : ℂ ≃+* ℂ)

theorem coeff_cancel (v : Sing.Betti S ℂ) :
    bCoeff S τ.symm.toRingHom.toAddMonoidHom (bCoeff S τ.toRingHom.toAddMonoidHom v) = v := by
  have eq : τ.symm.toRingHom.toAddMonoidHom.comp τ.toRingHom.toAddMonoidHom = .id ℂ :=
    AddMonoidHom.ext fun x => τ.symm_apply_apply x
  rw [bCoeff_bCoeff,eq,bCoeff_id]
  rfl

theorem coeff_bij : Function.Bijective (bCoeff S τ.toRingHom.toAddMonoidHom) :=
  ⟨Function.LeftInverse.injective (coeff_cancel τ),
    Function.RightInverse.surjective (coeff_cancel τ.symm)⟩

variable {R : Type} [CommRing R] (Y : QP R) (s : R →+* ℂ)
local notation "C" => Y.scene s

theorem period_coeff :
    ∃ A : (C).dR.H →ₛₗ[τ.toRingHom] (C).dR.H,
      Function.Bijective A ∧ (C).dR.H.Graded (C).dR.H A ∧
      ∀ u, (C).per (A u) = bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom ((C).per u) := by
  let b := bCoeff (Y.pt s) τ.toRingHom.toAddMonoidHom
  let P := smoothPeriod Y s
  let T : Y.B s ℂ →ₛₗ[τ.toRingHom] Y.B s ℂ :=
    { toFun := b
      map_add' := map_add _
      map_smul' := bCoeff_semilinear (Y.pt s) _ τ.toRingHom (map_mul τ.toRingHom) }
  let A := P.symm.toLinearMap.comp (T.comp P.toLinearMap)
  have eq (u) : (C).per (A u) = b ((C).per u) := P.apply_symm_apply _
  refine ⟨A,P.symm.bijective.comp ((coeff_bij τ).comp P.bijective),?_,eq⟩
  intro k u hu
  apply (C).per.deg_of₀ (C).per_bijective.injective
  rw [eq]
  exact b.deg₀ ((C).per.deg₀ hu)

theorem semi_harmonic [CompactSpace (Y.space.pt s)] {d : ℤ}
    (g : Kahler (C)) (hd : ∀ x, ((C).cdim x : ℤ) = d)
    (A : (C).dR.H →ₛₗ[τ.toRingHom] (C).dR.H) (hA : Function.Bijective A)
    (hgr : (C).dR.H.Graded (C).dR.H A) {a : ℂ} (ha : a ≠ 0)
    (hc : ∀ u, A (g.LHom.H u) = a • g.LHom.H (A u))
    {k : ℤ} {x : (C).dR.H} (hx : (C).dR.H.Deg k x) :
    A (harmonicWeyl g hd x) = a^(d-k) • harmonicWeyl g hd (A x) := by
  letI : RingHomInvPair τ.toRingHom τ.symm.toRingHom := ⟨by ext x; simp,by ext x; simp⟩
  letI : RingHomInvPair τ.symm.toRingHom τ.toRingHom := ⟨by ext x; simp,by ext x; simp⟩
  obtain ⟨e,f,h,t,he,hh,hw⟩ := cohom_triple g hd
  have hL : (C).dR.H.OfDeg (C).dR.H 2 e := by
    intro i u hu
    rw [he]
    apply g.deg_rep_iff.mp
    rw [g.rep_L]
    exact g.deg_L (g.deg_rep_iff.mpr hu)
  rw [← hw,← hw]
  exact weyl_semilinear (C).dR.H τ.toRingHom τ.symm.toRingHom
    (LinearEquiv.ofBijective A hA) hgr hL ha
    (fun u => by rw [he,he]; exact hc u) t hh hx
    (by rw [hw]; exact degree_harmonicWeyl g hd hx)

end AbsoluteHodge.Bridge.ObsGeom
