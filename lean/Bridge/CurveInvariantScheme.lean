module
public import Bridge.CurveInvariantCompact
public import Bridge.CurveInvariantAffine
public import Bridge.SpreadLift

/-! A monodromy-invariant rational class on the specified fiber of a
smooth projective family over an affine curve lifts on a smooth projective
compactification over the smaller field. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
  [Algebra ℚ k] [Algebra ℚ K] {a : k →+* R} {r : k →ₐ[ℚ] K}
  {Z : QP R} (hZ : Z.Proj) (ha : a.Smooth)
  (j : (Sch.spec a).pt r.toRingHom)
  {Y : SchFT K} {hs : Smooth Y.π} {hp : IsProjective Y.π}
  (e : Z.bc j.1 ≅ asQP Y hs hp) (t : K →ₐ[ℚ] ℂ)
  (p : ℕ)
local notation "n" => (2*(p:ℤ))

def curveMark (v : Betti (Cell.single Y) n t) :
    ((Z.bc j.1).B t.toRingHom ℚ).slice n :=
  (e.hom.B t.toRingHom ℚ).slice n ((cellBetti Y hs hp t.toRingHom ℚ n).symm v)

include ha in
theorem curve_invariant_lift [(Sch.spec a).IsAffineCurve]
    (v : Betti (Cell.single Y) n t)
    (hv : ∀ γ : PathQ ((Sch.spec a).map t.toRingHom rfl j) ((Sch.spec a).map t.toRingHom rfl j),
      ((hZ.woven.threaded (Param.spec a (t.comp r).toRingHom)).motionQ ℚ γ).slice n
        (curveMark j e t p v) = curveMark j e t p v) :
    ∃ (X : SchFT k), Smooth X.π ∧ IsProjective X.π ∧
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map r.toRingHom)
      (w : Betti (Cell.single X) n (t.comp r)),
      restrictB (u := r) (Cell.Along.single _ g hg) p t w = v := by
  let : CharZero k := (t.comp r).toRingHom.charZero
  obtain ⟨X,ht,hq,D,f,hD⟩ := compact_spread a ha Z
  let u := spreadFiber Z ha f j
  obtain ⟨g,hg,hg'⟩ := asQPAlong_full Y hs hp X ht hq r.toRingHom (e.inv ≫ u)
  obtain ⟨W,hW⟩ := (compact_invariant_iff Z hZ ha j t.toRingHom
    (asQP_proj X ht hq) D f hD (Bar.curve_isBouquet _ _) n (curveMark j e t p v)).mpr hv
  refine ⟨X,ht,hq,g,hg,cellBetti X ht hq (t.comp r).toRingHom ℚ n W,?_⟩
  have h := cellBetti_along r.toRingHom g hg ht hq hs hp t.toRingHom
    (Geo.hol_pt_comp (show t.toRingHom.comp r.toRingHom = (t.comp r).toRingHom from rfl))
    ℚ n W
  rw [hg'] at h
  refine h.symm.trans ?_
  apply (cellBetti Y hs hp t.toRingHom ℚ n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  apply (e.hom.B_bijective t.toRingHom ℚ).injective
  erw [QP.Hom.B_B, Iso.hom_inv_id_assoc]
  exact congrArg Subtype.val hW

end AbsoluteHodge.Bridge
