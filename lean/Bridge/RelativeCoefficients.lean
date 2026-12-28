module
public import Bridge.SeedParameterRel
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! Choose a general section on the generic fiber using coefficients in
the original base ring. Track the ideal of its zero scheme. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

variable {R K : Type} [CommRing R] [Field K] {ι κ : Type}

theorem choose_coefficients [Infinite R] (φ : R →+* K) (inj : Function.Injective φ)
    {P : (ι → K) → Prop} (h : ∀ᶠ c in generalCoefficients ι K, P c) :
    ∃ c : ι → R, P (φ ∘ c) := by
  obtain ⟨p,hp,ok⟩ := eventually_generalCoefficients.mp h
  by_contra! hn
  apply hp
  apply MvPolynomial.funext_set (fun _ => range φ) (fun _ => infinite_range_of_injective inj)
  intro x hx
  choose c hc using (fun i => show ∃ a, φ a = x i from hx i trivial)
  have e : φ ∘ c = x := funext hc
  rw [map_zero,← e]
  exact not_ne_iff.mp (mt (ok _) (hn c))

theorem stalk_section {X Y : Scheme.{0}} (u : Y ⟶ X) {I : X.IdealSheafData} {g : X.Raw}
    (h : ∀ x, I.stalk x = Ideal.span {g x}) (y : Y) :
    (I.comap u).stalk y = Ideal.span {u.rawMap g y} := by
  rw [stalk_comap,h,Ideal.map_span,Set.image_singleton]
  rfl

theorem coeff_pull [Fintype ι] {X Y : Scheme.{0}} {u : Y ⟶ X} {f : X ⟶ Sp R}
    {p : Y ⟶ Sp K} {φ : R →+* K} (sq : IsPullback u p f (Sp.map φ))
    (s : ι → X.Raw) (c : ι → R) :
    u.rawMap (∑ i, f.spCoord (c i) * s i) =
      ∑ i, p.spCoord ((φ ∘ c) i) * u.rawMap (s i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul,← comp_spCoord,sq.w,spCoord_comp_map]
  rfl

theorem transverse_on_fiber [Infinite R] {X Y : Scheme.{0}} {u : Y ⟶ X} {f : X ⟶ Sp R}
    {p : Y ⟶ Sp K} [QuasiCompact p] {φ : R →+* K}
    (sq : IsPullback u p f (Sp.map φ)) (inj : Function.Injective φ)
    {D : κ → X.IdealSheafData} (hd : f.SNC D) {L : X.Line} (ha : L.IsVeryAmple f) :
    ∃ (g : X.Raw) (I : X.IdealSheafData), L.Reg g ∧
      (∀ x, I.stalk x = Ideal.span {g x}) ∧
      p.SNC (fun i => (Option.elim i I D).comap u) := by
  obtain ⟨ι,fin,s,hs,e⟩ := isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  have : IsImmersion (prod.lift p (u ≫ hs.hom)) :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (isPullback_prodLift_of_isPullback sq _) e
  obtain ⟨c,hc⟩ := choose_coefficients φ inj ((hd.baseChange sq).bertini
    (reg_zero (u.lineMap L)) (hs.pull u).reg ((hs.hasCoords.comp u).jetSeparatesAt p))
  simp only [zero_add] at hc
  obtain ⟨J,hJ,snc⟩ := hc
  have rg := f.reg_sum_spCoord hs.reg c
  obtain ⟨I,hI⟩ := exists_ideal_line rg
  have eq : J = I.comap u := by
    apply ext_stalk
    intro y
    rw [hJ,stalk_section u hI,coeff_pull sq]
  subst J
  refine ⟨_,I,rg,hI,?_⟩
  convert snc using 1
  funext i
  cases i <;> rfl

#print axioms choose_coefficients
#print axioms transverse_on_fiber
end AbsoluteHodge.Bridge.Affine.Pencil
