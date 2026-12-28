module
public import OAI.NumberTheory.BirchSwinnertonDyer.Affine
public import Bridge.QPSite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Spread.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered

/-! Spreading the input variety over a smooth affine base and reaching an
algebraic point from the specified complex point of this base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic

variable {A : Type} [CommRing A] {k K : Type} [Field k] [Field K]

/-- Recover projectivity in the original category. -/
theorem asSFT_projective (X : QP A) (hp : X.Proj) : IsProjective (asSFT X).π := by
  obtain ⟨I,hi,u,hu⟩ := hp.exists_closed
  let e := Atlas.projectiveIso A I
  let z : X.space.scheme ⟶ Atlas.relative A I := u.hom.scheme ≫ e.inv
  have he : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have hz : IsClosedImmersion z.left := by
    rw [show z = _ from rfl, Over.comp_left]
    infer_instance
  refine ⟨I,hi,z.left ≫ prod.snd,?_⟩
  have hh : prod.lift (asSFT X).π (z.left ≫ prod.snd) = z.left := by
    apply prod.hom_ext
    · rw [prod.lift_fst]
      exact (Over.w z).symm
    · exact prod.lift_snd ..
  rw [hh]
  exact hz

/-- Identify the given scheme with the actual fiber, not just its Betti group. -/
theorem spread_pullback (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (Z : QP A) (j : A →+* K) (e : Z.bc j ≅ asQP Y hs hp) :
    ∃ g : Y.X ⟶ (asSFT Z).X, IsPullback g Y.π (asSFT Z).π (Sp.map j) := by
  let q : Y ≅ asSFT (Z.bc j) := (asSFTRecover Y hs hp).symm.trans
    ((qpToSFT K).mapIso e.symm)
  have h : IsPullback q.hom.hom Y.π (asSFT (Z.bc j)).π (𝟙 (Sp K)) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact q.hom.over⟩
  have hh := h.paste_horiz (Z.space.isPullback_bc j)
  rw [Category.id_comp] at hh
  exact ⟨_,hh⟩

variable (k) [CharZero k] [Algebra k K]

/-- Smooth projective spread over a smooth integral affine base with a specified
generic point. The generic field extension may have arbitrary transcendence degree. -/
theorem smooth_spread (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : IsDomain R)
      (_ : Algebra.Smooth k R) (_ : Algebra.FiniteType k R) (j : R →ₐ[k] K),
      Function.Injective j ∧ ∃ (Z : QP R), Z.Proj ∧ Nonempty (Z.bc j.toRingHom ≅ asQP Y hs hp) := by
  obtain ⟨i,Z,hZ,⟨e⟩⟩ := (Plate.Spread.proj (RingNet.finStageNet k K)
    (asQP Y hs hp) (asQP_proj Y hs hp)).exists
  let R := i.subalg
  have : Algebra.FiniteType k R := (R.fg_iff_finiteType).mp i.fg
  have : Algebra.IsSmoothAt k (⊥ : Ideal R) := by
    unfold Algebra.IsSmoothAt Localization.AtPrime
    rw [Ideal.primeCompl_bot]
    change Algebra.FormallySmooth k (FractionRing R)
    exact Algebra.FormallySmooth.of_perfectField
  have : Algebra.FinitePresentation k R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,hf,hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal R)
  let S := Localization.Away f
  let a := algebraMap R S
  let b := R.val.toRingHom
  have hb : Function.Injective b := Subtype.val_injective
  have hunit : ∀ y : Submonoid.powers f, IsUnit (b y) := by
    rintro ⟨_,n,rfl⟩
    change IsUnit (b (f ^ n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff b hb).mpr hf)).pow n
  let c : S →+* K := IsLocalization.lift hunit
  have hca : c.comp a = b := RingHom.ext (IsLocalization.lift_eq hunit)
  have hc : Function.Injective c := by
    apply (IsLocalization.lift_injective_iff hunit).mpr
    intro x y
    constructor
    · intro h
      rw [← hca]
      exact congrArg c h
    · exact fun h => congrArg a (hb h)
  let j : S →ₐ[k] K := { c with
    commutes' := by
      intro x
      rw [IsScalarTower.algebraMap_eq k R S]
      exact (DFunLike.congr_fun hca (algebraMap k R x)).trans (R.val.commutes x) }
  refine ⟨S,_,_,hc.isDomain c,hsm,inferInstance,j,hc,Z.bc a,hZ.bc a,?_⟩
  change Nonempty (Z.bc (c.comp a) ≅ asQP Y hs hp)
  rw [hca]
  exact ⟨e⟩


omit [CharZero k] [Algebra k K] in
/-- Every complex point of the smooth parameter scheme can be joined to
a point over the algebraically closed ground field. -/
theorem spread_path [IsAlgClosed k] {R : Type} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] (σ : k →+* ℂ) (x : (Sch.spec (algebraMap k R)).pt σ) :
    ∃ z : (Sch.spec (algebraMap k R)).pt (.id k),
      Joined x ((Sch.spec (algebraMap k R)).map σ rfl z) := by
  let U := Sch.spec (algebraMap k R)
  have : Smooth U.scheme.hom := by
    rw [Sch.smooth_spec_hom, RingHom.smooth_algebraMap]
    infer_instance
  have := U.openLC_pt σ
  obtain ⟨z,hz⟩ := U.component_contains_point σ x
  rw [← pathComponent_eq_connectedComponent] at hz
  exact ⟨z,hz⟩

end AbsoluteHodge.Bridge

