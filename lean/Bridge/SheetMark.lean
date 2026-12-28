module
public import Bridge.SheetLift
public import Bridge.LinePush
public import Bridge.LineGeneric

/-! Extend the original rational class by zero on the remaining sheets,
then recover the class along the original geometric inclusion. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate ExtQ Sing
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

set_option maxHeartbeats 900000 in
theorem sheet_mark {A R K : Type} [CommRing A] [CommRing R] [Field K] [Algebra ℚ K]
    {b : A →+* R} (hb : b.IsEtCover) {Z : QP R} (hZ : Z.Proj) (j : R →+* K) (a : ℚ →+* R)
    {Y : SchFT K} {hs : Smooth Y.π} {hp : IsProjective Y.π}
    (e : Z.bc j ≅ asQP Y hs hp) (t : K →ₐ[ℚ] ℂ)
    (p : ℕ) (v : Betti (Cell.single Y) (2*(p:ℤ)) t)
    (hv : Hodge Y p t v) :
    ∃ (u : asQP Y hs hp ⟶ (Z.restrict b hb.etale.smooth_ET).bc (j.comp b))
      (z : (((Z.restrict b hb.etale.smooth_ET).bc (j.comp b)).B t.toRingHom ℚ).slice (2*(p:ℤ))),
      complexBetti z.val ∈ (((Z.restrict b hb.etale.smooth_ET).bc (j.comp b)).MH t.toRingHom).F p ∧
      u.B t.toRingHom ℚ z.val = ((cellBetti Y hs hp t.toRingHom ℚ (2*(p:ℤ))).symm v).val := by
  let y : (Sch.spec a).pt (Algebra.ofId ℚ K).toRingHom := ⟨j,Subsingleton.elim ..⟩
  have h := marked_hodge (r := Algebra.ofId ℚ K) (Z := Z) y e t p v hv
  rw [inflateN_emb] at h
  obtain ⟨z,hz,eq⟩ := Disk.sheet_push b hb hZ (t.toRingHom.comp j) p
    (curveMark (r := Algebra.ofId ℚ K) (Z := Z) y e t p v) h
  let i : (Sch.spec b).pt (j.comp b) := ⟨j,rfl⟩
  let u := Z.fiberRestrict b hb.etale.smooth_ET i
  refine ⟨e.inv ≫ u,z,hz,?_⟩
  let w := (cellBetti Y hs hp t.toRingHom ℚ (2*(p:ℤ))).symm v
  have h' : u.B t.toRingHom ℚ z.val = e.hom.B t.toRingHom ℚ w.val := eq
  apply (e.hom.B_bijective t.toRingHom ℚ).injective
  rw [QP.Hom.B_B,Iso.hom_inv_id_assoc]
  exact h'

end AbsoluteHodge.Bridge
