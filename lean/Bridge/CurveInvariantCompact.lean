module
public import Bridge.CurveInvariantWeight
public import Bridge.CurveInvariant

/-! Descend the compactification image equality from complex to
rational coefficients and apply it on the specified geometric fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic

open Sing in
theorem compact_preimage (K : SNC ℂ) {V : QP ℂ} (hV : V.Proj) (g : V ⟶ K.U)
    (n : ℤ) (x : V.B (.id ℂ) ℚ) (dx : (V.B (.id ℂ) ℚ).Deg n x)
    (w : K.U.B (.id ℂ) ℚ) (e : g.B (.id ℂ) ℚ w = x) :
    ∃ y : K.X.B (.id ℂ) ℚ, (g ≫ K.j).B (.id ℂ) ℚ y = x := by
  let a := Algebra.linearMap ℚ ℂ
  obtain ⟨b,hb⟩ := a.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have hba : b.toAddMonoidHom.comp a.toAddMonoidHom = .id ℚ :=
    AddMonoidHom.ext fun z => DFunLike.congr_fun hb z
  have h := compact_preimage_complex K hV g n _ ((bCoeff _ a.toAddMonoidHom).deg₀ dx)
    (bCoeff _ a.toAddMonoidHom w)
    ((bPull_bCoeff (g.pt (.id ℂ)).hom.continuous _ w).trans (congrArg _ e))
  obtain ⟨y,hy⟩ := h
  refine ⟨bCoeff _ b.toAddMonoidHom y, ?_⟩
  refine (bPull_bCoeff ((g ≫ K.j).pt (.id ℂ)).hom.continuous _ y).trans ?_
  rw [hy, bCoeff_bCoeff, hba, bCoeff_id]
  rfl

variable {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
  {a : k →+* R} {r : k →+* K}
  (Z : QP R) (hZ : Z.Proj) (ha : a.Smooth)
  (j : (Sch.spec a).pt r) (t : K →+* ℂ)
  {X : QP k} (hX : X.Proj) (D : Boundary X) (f : Z.restrict a ha ⟶ X)
  (hf : D.Complement f)

include hX hf in
theorem compact_invariant_iff (hb : IsBouquet ((Sch.spec a).pt (t.comp r)))
    (n : ℤ) (v : ((Z.bc j.1).B t ℚ).slice n) :
    (∃ w : (X.B (t.comp r) ℚ).slice n,
      ((spreadFiber Z ha f j).B t ℚ).slice n w = v) ↔
      ∀ γ : PathQ ((Sch.spec a).map t rfl j) ((Sch.spec a).map t rfl j),
        ((hZ.woven.threaded (Param.spec a (t.comp r))).motionQ ℚ γ).slice n v = v := by
  rw [← curve_invariant_iff Z hZ ha j t hb]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨(f.B (t.comp r) ℚ).slice n w, Subtype.ext ?_⟩
    exact ((Z.fiberRestrict a ha j).B_B t ℚ (f.bc r) w.val).trans (congrArg Subtype.val hw)
  · rintro ⟨w,hw⟩
    let L : SNC k := ⟨X,hX,D,Z.restrict a ha,f,hf⟩
    have hy : ∃ y, (spreadFiber Z ha f j).B t ℚ y = v.val :=
      compact_preimage (L.bc (t.comp r)) ((hZ.bc j.1).bc t)
        ((Z.fiberRestrict a ha j).bc t) n v.val (DG.mem_slice.mp v.property)
        w.val (congrArg Subtype.val hw)
    obtain ⟨y,dy,ey⟩ := ((spreadFiber Z ha f j).B t ℚ).lift_deg₀
      (DG.mem_slice.mp v.property) hy
    exact ⟨⟨y,dy⟩, Subtype.ext ey⟩

end AbsoluteHodge.Bridge
