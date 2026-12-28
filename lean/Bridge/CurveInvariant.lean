module
public import Bridge.SpreadSpecial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Invariant

/-! Exactly which rational classes come from the open total space.
Use the original monodromy on the specified complex fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic

variable {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
  {a : k →+* R} {r : k →+* K}
  (Z : QP R) (hZ : Z.Proj) (ha : a.Smooth)
  (j : (Sch.spec a).pt r) (t : K →+* ℂ)

theorem curve_invariant_iff (hb : IsBouquet ((Sch.spec a).pt (t.comp r)))
    (n : ℤ) (v : ((Z.bc j.1).B t ℚ).slice n) :
    (∃ w : ((Z.restrict a ha).B (t.comp r) ℚ).slice n,
      ((Z.fiberRestrict a ha j).B t ℚ).slice n w = v) ↔
      ∀ γ : PathQ ((Sch.spec a).map t rfl j) ((Sch.spec a).map t rfl j),
        ((hZ.woven.threaded (Param.spec a (t.comp r))).motionQ ℚ γ).slice n v = v := by
  have : TopologicalSpace.MetrizableSpace ((Sch.spec a).pt (t.comp r)) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace ((QP.spec a ha).space.pt (t.comp r)))
  let T := hZ.woven.threaded (Param.spec a (t.comp r))
  let x := (Sch.spec a).map t rfl j
  let u := (Z.fiberRestrict a ha j).B t ℚ
  constructor
  · rintro ⟨w,rfl⟩ γ
    exact Subtype.ext (T.motionQ_toFiber ℚ (a := x) (b := x) γ w.val)
  · intro hv
    have hi : ∃ w, u w = v.val :=
      T.single.exists_toFiber_fixed (a := x) (M := ℚ) (y := v.val) hb
        (fun γ => congrArg Subtype.val (hv γ))
    obtain ⟨w,hw,he⟩ := u.lift_deg₀ (DG.mem_slice.mp v.property) hi
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩

end AbsoluteHodge.Bridge
