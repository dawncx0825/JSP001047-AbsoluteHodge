module
public import Bridge.CurveLine
public import Bridge.CurveChart
public import Bridge.HodgePreSpread
public import Bridge.CurveInvariantScheme

/-! A generic marked point cannot descend to the field of the base.
Check the Hodge condition on the very same sheet used for transport. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate ExtQ Sing
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

theorem no_line_descent {k R : Type} [Field k] [CommRing R] [IsDomain R]
    {a : k →+* R} (h : OverLine k a) {σ : k →+* ℂ} (x : (Sch.spec a).pt σ)
    (hx : Function.Injective x.1) (y : (Sch.spec a).pt (.id k)) :
    (Sch.spec a).map σ rfl y ≠ x := by
  obtain ⟨f,b,_,hb,he⟩ := h
  let d := b.comp (algebraMap k[X] (Localization.Away f))
  have hd : d.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway f)) hb.etale
  let : Algebra k[X] R := d.toAlgebra
  have : Algebra.Etale k[X] R := RingHom.etale_algebraMap.mp hd
  have hi : Function.Injective d := FaithfulSMul.algebraMap_injective k[X] R
  intro eq
  let c := y.1 (d X)
  have ec : d X = d (C c) := by
    apply hx
    rw [← eq]
    change σ c = σ (y.1 (d (algebraMap k k[X] c)))
    have e : d.comp (algebraMap k k[X]) = a := he
    exact congrArg σ ((DFunLike.congr_fun y.property c).symm.trans
      (congrArg y.val (DFunLike.congr_fun e c).symm))
  have h0 := congrArg (fun p : k[X] => p.coeff 1) (hi ec)
  simp at h0

theorem marked_hodge {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
    [Algebra ℚ k] [Algebra ℚ K] {a : k →+* R} {r : k →ₐ[ℚ] K}
    {Z : QP R} (j : (Sch.spec a).pt r.toRingHom)
    {Y : SchFT K} {hs : Smooth Y.π} {hp : IsProjective Y.π}
    (e : Z.bc j.1 ≅ asQP Y hs hp) (t : K →ₐ[ℚ] ℂ)
    (p : ℕ) (v : AbsoluteHodge.Betti (Cell.single Y) (2*(p:ℤ)) t)
    (hv : Hodge Y p t v) :
    (inflateN _ ℂ (2*(p:ℤ)) (emb ℂ (curveMark j e t p v))).val ∈
      ((Z.bc j.1).MH t.toRingHom).F p := by
  have h := (QP.MH_pull e.hom _).f _ (hodge_to_mh (hs := hs) (hp := hp) t p v hv)
  rw [inflateN_emb] at h ⊢
  unfold curveMark
  let w := (cellBetti Y hs hp t.toRingHom ℚ (2*(p:ℤ))).symm v
  have eq := bPull_bCoeff (e.hom.cont t.toRingHom) (algebraMap ℚ ℂ).toAddMonoidHom w.val
  change bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom (e.hom.B t.toRingHom ℚ w.val) ∈ _
  rw [← show e.hom.B t.toRingHom ℂ (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom w.val) =
    bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom (e.hom.B t.toRingHom ℚ w.val) from eq]
  exact h

end AbsoluteHodge.Bridge
