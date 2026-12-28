module
public import Bridge.SpreadSpecial

/-! Test the exact lifting equation from JSP-001047 on an algebraic fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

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

/-- The original rational class, transported to the chosen algebraic fiber. -/
def spreadMark (v : Betti (Cell.single Y) n t) :
    ((Z.bc z.1).B (t.comp r).toRingHom ℚ).slice n :=
  ((hZ.woven.threaded (Param.spec a (t.comp r).toRingHom)).motionQ ℚ (.mk γ)).slice n
    ((e.hom.B t.toRingHom ℚ).slice n ((cellBetti Y hs hp t.toRingHom ℚ n).symm v))

theorem spread_lift_test :
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map r.toRingHom),
    ∀ (p : ℕ) (w : Betti (Cell.single X) (2*(p:ℤ)) (t.comp r)) (v : Betti (Cell.single Y) (2*(p:ℤ)) t),
      restrictB (u := r) (Cell.Along.single _ g hg) p t w = v ↔
      ((spreadFiber Z ha f z).B (t.comp r).toRingHom ℚ).slice (2*(p:ℤ))
        ((cellBetti X ht hq (t.comp r).toRingHom ℚ (2*(p:ℤ))).symm w) =
        spreadMark hZ j e t z γ p v := by
  let u := spreadFiber Z ha f j
  obtain ⟨g,hg,hg'⟩ := asQPAlong_full Y hs hp X ht hq r.toRingHom (e.inv ≫ u)
  refine ⟨g,hg,fun p w v => ?_⟩
  let W := (cellBetti X ht hq (t.comp r).toRingHom ℚ (2*(p:ℤ))).symm w
  let V := (cellBetti Y hs hp t.toRingHom ℚ (2*(p:ℤ))).symm v
  have h := cellBetti_along r.toRingHom g hg ht hq hs hp t.toRingHom
    (Geo.hol_pt_comp (show t.toRingHom.comp r.toRingHom = (t.comp r).toRingHom from rfl))
    ℚ (2*(p:ℤ)) W
  rw [hg'] at h
  have hw : cellBetti X ht hq (t.comp r).toRingHom ℚ (2*(p:ℤ)) W = w :=
    LinearEquiv.apply_symm_apply _ _
  have hrv : restrictB (u := r) (Cell.Along.single _ g hg) p t w = v ↔
      (e.inv ≫ u).B t.toRingHom ℚ W.val = V.val := by
    have h' : cellBetti Y hs hp t.toRingHom ℚ (2*(p:ℤ)) (((e.inv ≫ u).B t.toRingHom ℚ).slice (2*(p:ℤ)) W) =
        restrictB (u := r) (Cell.Along.single _ g hg) p t w := by
      refine h.trans ?_
      exact congrArg (restrictB (u := r) (Cell.Along.single _ g hg) p t) hw
    have hv : cellBetti Y hs hp t.toRingHom ℚ (2*(p:ℤ)) V = v :=
      LinearEquiv.apply_symm_apply _ _
    rw [← h', ← hv, (cellBetti Y hs hp t.toRingHom ℚ (2*(p:ℤ))).injective.eq_iff]
    exact ⟨fun h'' => congrArg Subtype.val h'', fun h'' => Subtype.ext h''⟩
  rw [hrv]
  have hswap : (e.inv ≫ u).B t.toRingHom ℚ W.val = V.val ↔
      u.B t.toRingHom ℚ W.val = e.hom.B t.toRingHom ℚ V.val := by
    erw [← (e.hom.B_bijective t.toRingHom ℚ).injective.eq_iff, QP.Hom.B_B,
      Iso.hom_inv_id_assoc]
  rw [hswap]
  refine (special_fiber_test Z hZ ha f j t.toRingHom z γ ℚ W.val
    (e.hom.B t.toRingHom ℚ V.val)).trans ?_
  exact ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩

/-- Everything in the lifting problem except finding a spread and a Hodge
preimage on its compactification. In particular the special fiber and the
comparison path are constructed for the specified embedding. -/
theorem exists_spread_test [CharZero k] [IsAlgClosed k] (r : k →ₐ[ℚ] K)
    (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π) (t : K →ₐ[ℚ] ℂ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : IsDomain A)
      (_ : Algebra.Smooth k A) (_ : Algebra.FiniteType k A)
      (ha : (algebraMap k A).Smooth)
      (j : (Sch.spec (algebraMap k A)).pt r.toRingHom), Function.Injective j.1 ∧
    ∃ (Z : QP A) (hZ : Z.Proj) (e : Z.bc j.1 ≅ asQP Y hs hp),
      (∃ h : Y.X ⟶ (asSFT Z).X, IsPullback h Y.π (asSFT Z).π (Sp.map j.1)) ∧
    ∃ (z : (Sch.spec (algebraMap k A)).pt (.id k))
      (γ : Path ((Sch.spec (algebraMap k A)).map t.toRingHom rfl j)
        ((Sch.spec (algebraMap k A)).map (t.comp r).toRingHom rfl z))
      (X : SchFT k) (ht : Smooth X.π) (hq : IsProjective X.π)
      (D : Boundary (asQP X ht hq))
      (f : Z.restrict (algebraMap k A) ha ⟶ asQP X ht hq), D.Complement f ∧
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map r.toRingHom),
    ∀ (p : ℕ) (w : Betti (Cell.single X) (2*(p:ℤ)) (t.comp r))
      (v : Betti (Cell.single Y) (2*(p:ℤ)) t),
      restrictB (u := r) (Cell.Along.single _ g hg) p t w = v ↔
      ((spreadFiber Z ha f z).B (t.comp r).toRingHom ℚ).slice (2*(p:ℤ))
        ((cellBetti X ht hq (t.comp r).toRingHom ℚ (2*(p:ℤ))).symm w) =
        spreadMark hZ j e t z γ p v := by
  let : Algebra k K := r.toRingHom.toAlgebra
  obtain ⟨A,_,_,hd,hsm,hft,j,hj,Z,hZ,⟨e⟩⟩ := smooth_spread k Y hs hp
  let a := algebraMap k A
  have ha : a.Smooth := (RingHom.smooth_algebraMap).mpr hsm
  let b : (Sch.spec a).pt r.toRingHom :=
    ⟨j.toRingHom,RingHom.ext (fun x => j.commutes x)⟩
  obtain ⟨z,⟨γ⟩⟩ := spread_path k (t.comp r).toRingHom ((Sch.spec a).map t.toRingHom rfl b)
  obtain ⟨X,ht,hq,D,f,hD⟩ := compact_spread a ha Z
  exact ⟨A,_,_,hd,hsm,hft,ha,b,hj,Z,hZ,e,spread_pullback Y hs hp Z j.toRingHom e,
    z,γ,X,ht,hq,D,f,hD,spread_lift_test hZ b e t z γ ha f⟩

end AbsoluteHodge.Bridge
