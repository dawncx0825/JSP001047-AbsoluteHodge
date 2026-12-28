module
public import Bridge.CurveInvariantSpec

/-! A specified rational class of finite monodromy orbit becomes invariant
on a finite étale cover, above the original point. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Common Plate
open scoped Common.Analytic

variable {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
  {a : k →+* R} {r : k →+* K}
  {Z : QP R} (hZ : Z.Proj) (ha : a.Smooth)
  (j : (Sch.spec a).pt r) (t : K →+* ℂ) (n : ℤ) (v : ((Z.bc j.1).B t ℚ).slice n)

def FiniteCurveOrbit : Prop :=
  (Set.range (fun γ : PathQ ((Sch.spec a).map t rfl j) ((Sch.spec a).map t rfl j) =>
    ((hZ.woven.threaded (Param.spec a (t.comp r))).motionQ ℚ γ).slice n v)).Finite

include ha in
theorem finite_curve_orbit_cover [IsAlgClosed k] [IsAlgClosed K]
    [(Sch.spec a).IsAffineCurve] (hv : FiniteCurveOrbit hZ j t n v) :
    ∃ (S : Type) (_ : CommRing S) (b : R →+* S), b.IsEtCover ∧ (Sch.spec (b.comp a)).IsAffineCurve ∧
      ∃ z : (Sch.spec (b.comp a)).pt r, (Sch.specMap b rfl).app r z = j ∧
      ∃ w : (((Z.bc b).bc z.1).B t ℚ).slice n, HEq w v ∧
        ∀ γ : PathQ ((Sch.spec (b.comp a)).map t rfl z) ((Sch.spec (b.comp a)).map t rfl z),
          (((hZ.bc b).woven.threaded (Param.spec (b.comp a) (t.comp r))).motionQ ℚ γ).slice n w = w := by
  have : OpenLC ((Sch.spec a).pt (t.comp r)) :=
    inferInstanceAs (OpenLC ((QP.spec a ha).space.pt (t.comp r)))
  let T := hZ.woven.threaded (Param.spec a (t.comp r))
  have h : (Set.range fun p : PathQ ((Sch.spec a).map t rfl j)
      ((Sch.spec a).map t rfl j) => (T.transport ℚ).along p v.val).Finite := by
    apply (Set.Finite.image Subtype.val hv).subset
    rintro _ ⟨p,rfl⟩
    exact ⟨_,⟨p,rfl⟩,rfl⟩
  obtain ⟨S,i,b,hb,hc,z,hz,w,hw,he⟩ := spec_orbit_cover r t (T.transport ℚ) j v.val h
  subst j
  refine ⟨S,i,b,hb,hc,z,rfl,v,HEq.rfl,?_⟩
  intro γ
  apply Subtype.ext
  have hh := hw.fixed _ γ
  have he' := eq_of_heq he
  rw [he'] at hh
  induction γ using Path.Homotopic.Quotient.ind with
  | mk γ => exact hh

open OAI.NumberTheory.Transcendence

include ha in
theorem curve_finite_lift [IsAlgClosed k] [IsAlgClosed K] [Algebra ℚ k] [Algebra ℚ K]
    [(Sch.spec a).IsAffineCurve] {r : k →ₐ[ℚ] K}
    (j : (Sch.spec a).pt r.toRingHom)
    {Y : SchFT K} {hs : Smooth Y.π} {hp : IsProjective Y.π}
    (e : Z.bc j.1 ≅ asQP Y hs hp) (t : K →ₐ[ℚ] ℂ)
    (p : ℕ) (v : Betti (Cell.single Y) (2*(p:ℤ)) t)
    (hv : FiniteCurveOrbit hZ j t.toRingHom (2*(p:ℤ)) (curveMark j e t p v)) :
    ∃ (X : SchFT k), Smooth X.π ∧ IsProjective X.π ∧
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map r.toRingHom)
      (w : Betti (Cell.single X) (2*(p:ℤ)) (t.comp r)),
      restrictB (u := r) (Cell.Along.single _ g hg) p t w = v := by
  obtain ⟨S,i,b,hb,hc,z,hz,w,hw,hfix⟩ :=
    finite_curve_orbit_cover hZ ha j t.toRingHom _ _ hv
  subst j
  have e' := eq_of_heq hw
  subst w
  exact curve_invariant_lift (hZ.bc b) (RingHom.Smooth.comp ha hb.etale.smooth_ET) z e t p v hfix

end AbsoluteHodge.Bridge
