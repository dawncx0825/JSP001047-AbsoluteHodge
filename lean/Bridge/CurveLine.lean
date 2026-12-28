module
public import OAI.NumberTheory.BirchSwinnertonDyer.EtCover
public import Bridge.CurveAway
public import Bridge.CurveSpread

/-! A marked relative curve model and the exact monodromy condition on it. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  {K : Type} [Field K] [Algebra k K]

def OverLine {R : Type} [CommRing R] (a : k →+* R) : Prop :=
  ∃ (f : k[X]) (b : Localization.Away f →+* R), f ≠ 0 ∧ b.IsEtCover ∧
    b.comp ((algebraMap k[X] (Localization.Away f)).comp (algebraMap k k[X])) = a

theorem line_spread (hd : Algebra.trdeg k K = 1)
    (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (a : k →+* R)
      (_ : (Sch.spec a).IsAffineCurve) (_ : a.Smooth)
      (j : (Sch.spec a).pt (algebraMap k K)), Function.Injective j.1 ∧ OverLine k a ∧
      ∃ (Z : QP R), Z.Proj ∧ Nonempty (Z.bc j.1 ≅ asQP Y hs hp) := by
  obtain ⟨_,_,_,_,_⟩ := line_field k K hd
  obtain ⟨S,_,_,_,_,j,hj,Z,hZ,⟨e⟩⟩ := etale_model k[X] (FractionRing k[X]) Y hs hp
  let F := FractionRing k[X]
  have : Algebra.IsAlgebraic k[X] F := IsLocalization.isAlgebraic F (nonZeroDivisors k[X])
  have : Algebra.IsAlgebraic k[X] K := Algebra.IsAlgebraic.trans k[X] F K
  have : Algebra.IsAlgebraic k[X] S := .of_injective j hj
  obtain ⟨f,hf,hfin,het⟩ := curve_away k[X] S
  let y := algebraMap k[X] S f
  have hy : j y ≠ 0 := by
    rw [show j y = _ from j.commutes f, IsScalarTower.algebraMap_apply k[X] F K]
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective k[X] F)).mpr hf)
  let R := Localization.Away y
  let u := algebraMap S R
  have hu : ∀ t : Submonoid.powers y, IsUnit (j.toRingHom t) := by
    rintro ⟨_,n,rfl⟩
    change IsUnit (j (y ^ n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hy).pow n
  let c : R →+* K := IsLocalization.lift hu
  have hcu : c.comp u = j.toRingHom := RingHom.ext (IsLocalization.lift_eq hu)
  have hci : Function.Injective c := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    exact fun x z => ⟨fun h => by rw [← hcu]; exact congrArg c h,fun h => congrArg u (hj h)⟩
  have : IsDomain R := hci.isDomain c
  have : Algebra.Etale k[X] R := Algebra.Etale.comp k[X] S R
  let a := (algebraMap k[X] R).comp (algebraMap k k[X])
  have hc := curve_isAffineCurve k R
  have hs' : Smooth (Sch.spec a).scheme.hom := by
    have := hc.smoothDim
    exact SmoothOfRelativeDimension.smooth 1 _
  have ha : a.Smooth := (Sch.smooth_spec_hom a).mp hs'
  have he : c.comp a = algebraMap k K := by
    apply RingHom.ext
    intro x
    change c (algebraMap k[X] R (algebraMap k k[X] x)) = _
    rw [IsScalarTower.algebraMap_apply k[X] S R,IsScalarTower.algebraMap_apply k k[X] K]
    exact (DFunLike.congr_fun hcu _).trans (j.commutes _)
  refine ⟨R,_,inferInstance,a,hc,ha,⟨c,he⟩,hci,⟨f,Localization.awayMap (algebraMap k[X] S) f,hf,
    ⟨hfin,het⟩,?_⟩,Z.bc u,hZ.bc u,?_⟩
  · apply RingHom.ext
    intro x
    unfold a Localization.awayMap IsLocalization.Away.map
    simp only [RingHom.comp_apply ]
    rw [IsLocalization.map_eq]
    exact (IsScalarTower.algebraMap_apply k[X] S R _).symm
  · change Nonempty (Z.bc (c.comp u) ≅ asQP Y hs hp)
    rw [hcu]
    exact ⟨e⟩

end AbsoluteHodge.Bridge
