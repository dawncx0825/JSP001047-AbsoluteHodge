module
public import Bridge.HodgePreLift
public import Bridge.HodgeOrbit

/-! Any rational Betti preimage on an algebraic compactification suffices.
Hodgeness is assumed only at the original specified complex embedding.
The output uses Plate's Hodge filtration, hence gives a finite orbit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Common Plate ExtQ Sing
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence
open AbsoluteHodge.Polar

variable {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
  [Algebra ℚ k] [Algebra ℚ K] {a : k →+* R} {r : k →ₐ[ℚ] K}
  {Z : QP R} (hZ : Z.Proj) (j : (Sch.spec a).pt r.toRingHom)
  {Y : SchFT K} {hs : Smooth Y.π} {hp : IsProjective Y.π}
  (e : Z.bc j.1 ≅ asQP Y hs hp)
  (t : K →ₐ[ℚ] ℂ) (z : (Sch.spec a).pt (.id k))
  (γ : Path ((Sch.spec a).map t.toRingHom rfl j)
    ((Sch.spec a).map (t.comp r).toRingHom rfl z))
  (ha : a.Smooth) {X : SchFT k} {ht : Smooth X.π} {hq : IsProjective X.π}
  (f : Z.restrict a ha ⟶ asQP X ht hq) (p : ℕ)
local notation "n" => (2*(p:ℤ))

theorem hodge_to_mh (v : AbsoluteHodge.Betti (Cell.single Y) n t)
    (hv : Hodge Y p t v) :
    (inflateN _ ℂ n (emb ℂ ((cellBetti Y hs hp t.toRingHom ℚ n).symm v))).val ∈
      ((asQP Y hs hp).MH t.toRingHom).F p := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  have h := transfer_step Y hs hp t.toRingHom n p (schemeTransfer Y hs hp t.toRingHom p)
    (inflateN _ ℂ n (emb ℂ ((cellBetti Y hs hp t.toRingHom ℚ n).symm v))) (by
      rw [cellBetti_extend,LinearEquiv.apply_symm_apply]
      exact hv)
  obtain ⟨u,hu,eu⟩ := h
  exact eu ▸ (((asQP Y hs hp).dRF_tracks t.toRingHom (asQP_proj Y hs hp) p).mem u).mpr hu

theorem mh_to_plate [Algebra.IsAlgebraic ℚ k] (s : k →ₐ[ℚ] ℂ)
    (w : AbsoluteHodge.Betti (Cell.single X) n s)
    (h : (inflateN _ ℂ n (emb ℂ ((cellBetti X ht hq s.toRingHom ℚ n).symm w))).val ∈
      ((asQP X ht hq).MH s.toRingHom).F p) :
    emb ℂ (plateClass X ht hq p s w) ∈ ((asQP X ht hq).realizeN (point s).toRingHom n).F p := by
  apply ((asQP X ht hq).mem_realizeN_F _ _ _ _).mpr
  unfold plateClass
  have aux (c : k →+* ℂ) (he : s.toRingHom = c) :
      (inflateN _ ℂ n (emb ℂ ((cellBetti X ht hq c ℚ n).symm
        (cast (congrArg (fun u : k →+* ℂ => ↥((Cell.single X).HB (Sp.pt u) ℚ n)) he) w)))).val ∈
      ((asQP X ht hq).MH c).F p := by
    subst c
    exact h
  exact aux _ (arch_point s).symm

theorem spread_hodge_preimage [Algebra.IsAlgebraic ℚ k]
    (v : AbsoluteHodge.Betti (Cell.single Y) n t) (hv : Hodge Y p t v)
    (w : AbsoluteHodge.Betti (Cell.single X) n (t.comp r))
    (hw : ((spreadFiber Z ha f z).B (t.comp r).toRingHom ℚ).slice n
      ((cellBetti X ht hq (t.comp r).toRingHom ℚ n).symm w) = spreadMark hZ j e t z γ p v) :
    ∃ w' : AbsoluteHodge.Betti (Cell.single X) n (t.comp r),
      emb ℂ (plateClass X ht hq p (t.comp r) w') ∈
        ((asQP X ht hq).realizeN (point (t.comp r)).toRingHom n).F p ∧
      ((spreadFiber Z ha f z).B (t.comp r).toRingHom ℚ).slice n
        ((cellBetti X ht hq (t.comp r).toRingHom ℚ n).symm w') = spreadMark hZ j e t z γ p v := by
  let W := (cellBetti X ht hq (t.comp r).toRingHom ℚ n).symm w
  let V := (cellBetti Y hs hp t.toRingHom ℚ n).symm v
  let g := spreadFiber Z ha f j
  let u := spreadFiber Z ha f z
  have generic : g.B t.toRingHom ℚ W.val = e.hom.B t.toRingHom ℚ V.val :=
    (special_fiber_test Z hZ ha f j t.toRingHom z γ ℚ W.val _).mpr (congrArg Subtype.val hw)
  have same (x y : (asQP X ht hq).B (t.comp r).toRingHom ℂ)
      (eq : g.B t.toRingHom ℂ x = g.B t.toRingHom ℂ y) :
      u.B (t.comp r).toRingHom ℂ x = u.B (t.comp r).toRingHom ℂ y :=
    ((special_fiber_test Z hZ ha f j t.toRingHom z γ ℂ x _).mp eq).trans
      ((special_fiber_test Z hZ ha f j t.toRingHom z γ ℂ y _).mp rfl).symm
  have good : g.B t.toRingHom ℂ (inflateN _ ℂ n (emb ℂ W)).val ∈
      ((Z.bc j.1).MH t.toRingHom).F p := by
    have eq : g.B t.toRingHom ℂ (inflateN _ ℂ n (emb ℂ W)).val =
        e.hom.B t.toRingHom ℂ (inflateN _ ℂ n (emb ℂ V)).val := by
      rw [inflateN_emb,inflateN_emb]
      exact (bPull_bCoeff (g.pt t.toRingHom).hom.continuous _ W.val).trans
        ((congrArg (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom) generic).trans
          (bPull_bCoeff (e.hom.pt t.toRingHom).hom.continuous _ V.val).symm)
    rw [eq]
    exact (QP.MH_pull e.hom _).f _ (hodge_to_mh t p v hv)
  have good' := plate_restrict_strict p t.toRingHom g u same _ good
  obtain ⟨v',hv',ev'⟩ := lift_at_arch (point (t.comp r)).toRingHom p
    (asQP_proj X ht hq) (hZ.bc z.1) u _ (arch_point (t.comp r)).symm W good'
  refine ⟨cellBetti X ht hq (t.comp r).toRingHom ℚ n v',mh_to_plate p _ _ ?_,?_⟩
  · rw [LinearEquiv.symm_apply_apply]
    exact hv'
  · rw [LinearEquiv.symm_apply_apply, ← hw]
    exact Subtype.ext ev'

end AbsoluteHodge.Bridge
