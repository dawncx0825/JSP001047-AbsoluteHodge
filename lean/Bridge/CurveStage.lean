module
public import Bridge.Spread
public import OAI.NumberTheory.Transcendence.Fields.Core
public import Mathlib.RingTheory.Etale.Locus

/-! Choose a finite stage over a line and shrink it around the marked point.
The generic étaleness argument adapts BSD.Common.Sch.SliceEtale. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Common Plate
open scoped nonZeroDivisors

variable (k K : Type) [Field k] [Field K] [CharZero k] [Algebra k K]

omit [CharZero k] in
theorem line_field (hd : Algebra.trdeg k K = 1) :
    ∃ (_ : Algebra k[X] K) (_ : IsScalarTower k k[X] K)
      (_ : Algebra (FractionRing k[X]) K) (_ : IsScalarTower k[X] (FractionRing k[X]) K),
      Algebra.IsAlgebraic (FractionRing k[X]) K := by
  obtain ⟨x,hx⟩ : ∃ x : K, Transcendental k x := by
    by_contra! h
    have h' : Algebra.IsAlgebraic k K := ⟨fun x => not_not.mp (h x)⟩
    exact one_ne_zero (hd.symm.trans (trdeg_eq_zero_iff.mpr h'))
  let u : k[X] →ₐ[k] K := aeval x
  let : Algebra k[X] K := u.toRingHom.toAlgebra
  have hs : IsScalarTower k k[X] K := .of_algebraMap_eq (fun x => (u.commutes x).symm)
  have hi : Function.Injective (algebraMap k[X] K) := transcendental_iff_injective.mp hx
  let F := FractionRing k[X]
  let : Algebra F K := (IsFractionRing.lift hi (K := F)).toAlgebra
  have hh : IsScalarTower k[X] F K :=
    .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hi x).symm
  have : IsScalarTower k F K := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k k[X] F, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have ha : Algebra.IsAlgebraic k[X] F := IsLocalization.isAlgebraic F (nonZeroDivisors k[X])
  have hF : Algebra.trdeg k F = 1 := by
    rw [← trdeg_add_eq k k[X], trdeg_eq_zero (R := k[X]), add_zero, Polynomial.trdeg_of_isDomain]
  have he := trdeg_add_eq k F (A := K)
  rw [hF,hd,add_comm] at he
  refine ⟨_,hs,_,hh,trdeg_eq_zero_iff.mp ?_⟩
  exact le_zero_iff.mp ((add_le_add_iff_of_lt_aleph0 one_lt_aleph0).mp (by rw [he,zero_add]))

section
variable {S : Type} [CommRing S]
variable (F : Type) [Field F] [CharZero F] {L : Type} [Field L]
variable [Algebra S F] [IsFractionRing S F]
variable [Algebra S L] [Algebra F L] [IsScalarTower S F L] [Algebra.IsAlgebraic F L]

include F

private lemma formally_etale {B : Type} [Field B] [Algebra S B] (i : B →ₐ[S] L) :
    Algebra.FormallyEtale S B := by
  have hinj : Function.Injective (algebraMap S L) := by
    rw [IsScalarTower.algebraMap_eq S F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective S F)
  have hb : Function.Injective (algebraMap S B) := fun x y e =>
    hinj (by rw [← i.commutes, ← i.commutes, e])
  let := (IsFractionRing.lift hb (K := F)).toAlgebra
  have : IsScalarTower S F B := .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hb x).symm
  have he : i.toRingHom.comp (algebraMap F B) = algebraMap F L :=
    IsFractionRing.ringHom_ext (A := S) fun x => by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
      exact i.commutes x
  have : Algebra.IsAlgebraic F B :=
    .of_injective ⟨i.toRingHom, RingHom.congr_fun he⟩ i.injective
  have := Algebra.FormallyEtale.of_isSeparable F B
  have : Algebra.FormallyEtale S F := .of_isLocalization S⁰
  exact .comp S F B

private lemma shrink_etale [IsNoetherianRing S]
    (A : Subalgebra S L) (h : A.FG) :
    ∃ f : A, f ≠ 0 ∧ Algebra.Etale S (Localization.Away f) := by
  have := A.fg_iff_finiteType.mp h
  let p : Ideal A := ⊥
  have : Algebra.IsEtaleAt S p := by
    let B := Localization.AtPrime p
    have : IsFractionRing A B := by
      have e : A⁰ = p.primeCompl := by ext; exact mem_nonZeroDivisors_iff_ne_zero
      change IsLocalization A⁰ B
      rw [e]; infer_instance
    let : Field B := IsFractionRing.toField A
    exact formally_etale F (IsFractionRing.liftAlgHom (g := A.val) Subtype.val_injective)
  have : Algebra.FinitePresentation S A := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨f, hf, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := S) p
  exact ⟨f,hf,he⟩
end

variable {K} in
theorem etale_model (B : Type) [CommRing B] [IsNoetherianRing B]
    (F : Type) [Field F] [CharZero F] [Algebra B F] [IsFractionRing B F]
    [Algebra B K] [Algebra F K] [IsScalarTower B F K] [Algebra.IsAlgebraic F K]
    (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra B R) (_ : IsDomain R)
      (_ : Algebra.Etale B R) (j : R →ₐ[B] K), Function.Injective j ∧
      ∃ (Z : QP R), Z.Proj ∧ Nonempty (Z.bc j.toRingHom ≅ asQP Y hs hp) := by
  obtain ⟨i,Z,hZ,⟨e⟩⟩ := (Plate.Spread.proj (RingNet.finStageNet B K)
    (asQP Y hs hp) (asQP_proj Y hs hp)).exists
  let R := i.subalg
  obtain ⟨f,hf,he⟩ := shrink_etale F R i.fg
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
  let j : S →ₐ[B] K := { c with
    commutes' := by
      intro x
      rw [IsScalarTower.algebraMap_eq B R S]
      exact (DFunLike.congr_fun hca (algebraMap B R x)).trans (R.val.commutes x) }
  refine ⟨S,_,_,hc.isDomain c,he,j,hc,Z.bc a,hZ.bc a,?_⟩
  change Nonempty (Z.bc (c.comp a) ≅ asQP Y hs hp)
  rw [hca]
  exact ⟨e⟩

end AbsoluteHodge.Bridge
