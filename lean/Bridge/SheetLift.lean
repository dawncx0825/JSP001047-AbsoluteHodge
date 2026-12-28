module
public import Bridge.CurveInvariantFinite
public import Bridge.CurveInvariantAffine
public import Bridge.SpreadLift

/-! The specified fiber may be just one sheet of the family. A finite
monodromy orbit of a preimage on the full fiber suffices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
  [Algebra ℚ k] [Algebra ℚ K] {a : k →+* R} {r : k →ₐ[ℚ] K}
  {Z : QP R} (hZ : Z.Proj) (ha : a.Smooth)
  (j : (Sch.spec a).pt r.toRingHom)
  {Y : SchFT K} {hs : Smooth Y.π} {hp : IsProjective Y.π}
  (u₀ : asQP Y hs hp ⟶ Z.bc j.1) (t : K →ₐ[ℚ] ℂ)
  (p : ℕ)
local notation "n" => (2*(p:ℤ))

include ha in
theorem sheet_invariant_lift [(Sch.spec a).IsAffineCurve]
    (v : Betti (Cell.single Y) n t)
    (z : ((Z.bc j.1).B t.toRingHom ℚ).slice n)
    (hz : u₀.B t.toRingHom ℚ z.val = ((cellBetti Y hs hp t.toRingHom ℚ n).symm v).val)
    (hv : ∀ γ : PathQ ((Sch.spec a).map t.toRingHom rfl j) ((Sch.spec a).map t.toRingHom rfl j),
      ((hZ.woven.threaded (Param.spec a (t.comp r).toRingHom)).motionQ ℚ γ).slice n
        z = z) :
    ∃ (X : SchFT k), Smooth X.π ∧ IsProjective X.π ∧
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map r.toRingHom)
      (w : Betti (Cell.single X) n (t.comp r)),
      restrictB (u := r) (Cell.Along.single _ g hg) p t w = v := by
  let : CharZero k := (t.comp r).toRingHom.charZero
  obtain ⟨X,ht,hq,D,f,hD⟩ := compact_spread a ha Z
  let u := spreadFiber Z ha f j
  obtain ⟨g,hg,hg'⟩ := asQPAlong_full Y hs hp X ht hq r.toRingHom (u₀ ≫ u)
  obtain ⟨W,hW⟩ := (compact_invariant_iff Z hZ ha j t.toRingHom
    (asQP_proj X ht hq) D f hD (Bar.curve_isBouquet _ _) n z).mpr hv
  refine ⟨X,ht,hq,g,hg,cellBetti X ht hq (t.comp r).toRingHom ℚ n W,?_⟩
  have h := cellBetti_along r.toRingHom g hg ht hq hs hp t.toRingHom
    (Geo.hol_pt_comp (show t.toRingHom.comp r.toRingHom = (t.comp r).toRingHom from rfl))
    ℚ n W
  rw [hg'] at h
  refine h.symm.trans ?_
  apply (cellBetti Y hs hp t.toRingHom ℚ n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  change ((u₀ ≫ u).B t.toRingHom ℚ) W.val = _
  rw [← hz, ← QP.Hom.B_B]
  exact congrArg (u₀.B t.toRingHom ℚ) (congrArg Subtype.val hW)

include ha in
theorem sheet_finite_lift [IsAlgClosed k] [IsAlgClosed K] [(Sch.spec a).IsAffineCurve]
    (v : Betti (Cell.single Y) n t)
    (z : ((Z.bc j.1).B t.toRingHom ℚ).slice n)
    (hz : u₀.B t.toRingHom ℚ z.val = ((cellBetti Y hs hp t.toRingHom ℚ n).symm v).val)
    (hv : FiniteCurveOrbit hZ j t.toRingHom n z) :
    ∃ (X : SchFT k), Smooth X.π ∧ IsProjective X.π ∧
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map r.toRingHom)
      (w : Betti (Cell.single X) n (t.comp r)),
      restrictB (u := r) (Cell.Along.single _ g hg) p t w = v := by
  obtain ⟨S,i,b,hb,hc,x,hx,w,hw,hfix⟩ :=
    finite_curve_orbit_cover hZ ha j t.toRingHom _ _ hv
  subst j
  have e' := eq_of_heq hw
  subst w
  exact sheet_invariant_lift (hZ.bc b) (RingHom.Smooth.comp ha hb.etale.smooth_ET) x u₀ t p v z hz hfix

end AbsoluteHodge.Bridge
