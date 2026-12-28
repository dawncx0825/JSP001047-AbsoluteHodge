module
public import Bridge.SheetMark
public import Bridge.RationalSquare
public import Bridge.LineTarget

/-! Persistence on slices of a family defined over the rationals suffices.
The genericity test concerns the full affine parameter tuple. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing ExtQ
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence Groups MumfordTate Cell
attribute [local instance 2000] IntermediateField.algebra'

def RationalSlices : Prop :=
  ∀ (n : ℕ) (f : Parameters n) (Z : QP (Localization.Away f)) (hZ : Z.Proj)
    (k K : Type) [Field k] [Field K] (r : k →+* K) (t : K →+* ℂ)
    (g : k[X]) (u : Localization.Away f →+* Localization.Away g)
    (y : (Sch.spec (punctured g)).pt r),
    Function.Injective ((y.1.comp u).comp (algebraMap (Parameters n) (Localization.Away f))) →
    ∀ (p : ℕ) (z : (((Z.bc u).bc y.1).B t ℚ).slice (2*(p:ℤ))),
      complexBetti z.val ∈ (((Z.bc u).bc y.1).MH t).F p →
      HodgeReturns y t p z (hZ.bc u)

variable {k K : Type} [Field k] [Field K] [Algebra ℚ k] [Algebra ℚ K]
    [IsAlgClosed k] [IsAlgClosed K] {r : k →ₐ[ℚ] K}
    {Y : SchFT K} {hs : Smooth Y.π} {hp : IsProjective Y.π}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
theorem slice_preimage (h : RationalSlices) {n : ℕ} {f : Parameters n}
    {Z : QP (Localization.Away f)} (hZ : Z.Proj)
    {g : k[X]} (hg : g ≠ 0) (u : Localization.Away f →+* Localization.Away g)
    (y : (Sch.spec (punctured g)).pt r.toRingHom)
    (x : Localization.Away f →+* K) (hy : y.1.comp u = x)
    (hx : Function.Injective (x.comp (algebraMap (Parameters n) (Localization.Away f))))
    (t : K →ₐ[ℚ] ℂ) (p : ℕ) (v : Betti (single Y) (2*(p:ℤ)) t)
    (l : asQP Y hs hp ⟶ Z.bc x) (z : ((Z.bc x).B t.toRingHom ℚ).slice (2*(p:ℤ)))
    (hz : complexBetti z.val ∈ ((Z.bc x).MH t.toRingHom).F p)
    (hl : l.B t.toRingHom ℚ z.val = ((cellBetti Y hs hp t.toRingHom ℚ (2*(p:ℤ))).symm v).val) :
    ∃ (X : SchFT k), Smooth X.π ∧ IsProjective X.π ∧
    ∃ (a : Y.X ⟶ X.X) (ha : a ≫ X.π = Y.π ≫ Sp.map r.toRingHom)
      (w : Betti (single X) (2*(p:ℤ)) (t.comp r)),
      restrictB (u := r) (Along.single _ a ha) p t w = v := by
  subst x
  let _ : CharZero k := (t.comp r).toRingHom.charZero
  have : IsDomain (Localization.Away g) := IsLocalization.Away.isDomain _ hg
  have hc : (Sch.spec (punctured g)).IsAffineCurve := curve_isAffineCurve k (Localization.Away g)
  have hsm : Smooth (Sch.spec (punctured g)).scheme.hom := by
    have : SmoothOfRelativeDimension 1 (Sch.spec (punctured g)).scheme.hom := hc.smoothDim
    exact SmoothOfRelativeDimension.smooth 1 _
  have ha : (punctured g).Smooth := (Sch.smooth_spec_hom _).mp hsm
  have ret := h n f Z hZ k K r.toRingHom t.toRingHom g u y hx p z hz
  exact sheet_finite_lift (Y := Y) (hs := hs) (hp := hp) (hZ.bc u) ha (r := r) y l t p v z hl
    (finite_curve_orbit_of_hodge (X := Z.bc u) y t.toRingHom p z (hZ.bc u) ret)

end AbsoluteHodge.Bridge
