module
public import Bridge.DefectSlice

/-! The fixed part is preserved by every opposed-filtration projection.
No rational descent of the individual projections is needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Common Plate Sing
open scoped Common.Analytic

variable {R k : Type} [CommRing R] [Field k] {a : k →+* R} {s : k →+* ℂ}
    {Z : QP R} (hZ : Z.Proj) (ha : a.Smooth)
    {x y : (Sch.spec a).pt s} {n : ℤ}
local notation "T" => hZ.woven.threaded (Param.spec a s)

theorem motion_spread {X : QP k} (f : Z.restrict a ha ⟶ X)
    (γ : PathQ x y) (w : (X.B s ℂ).slice n) :
    ((T).motionQ ℂ γ).slice n (((spreadFiber Z ha f x).B (.id ℂ) ℂ).slice n w) =
      ((spreadFiber Z ha f y).B (.id ℂ) ℂ).slice n w := by
  apply Subtype.ext
  exact (congrArg ((T).motionQ ℂ γ)
    (((Z.fiberRestrict a ha x).B_B (.id ℂ) ℂ (f.bc s) w.val).symm)).trans
    (((T).motionQ_toFiber ℂ γ (f.B s ℂ w.val)).trans
      ((Z.fiberRestrict a ha y).B_B (.id ℂ) ℂ (f.bc s) w.val))

theorem defect_spread {X : QP k} (hX : X.Proj) (f : Z.restrict a ha ⟶ X)
    (γ : PathQ x y) (p : ℤ) (w : (X.B s ℂ).slice n) :
    ((T).motionQ ℂ γ).slice n
      (defect hZ x.1 n p (((spreadFiber Z ha f x).B (.id ℂ) ℂ).slice n w)) =
    defect hZ y.1 n p (((spreadFiber Z ha f y).B (.id ℂ) ℂ).slice n w) := by
  exact (congrArg (((T).motionQ ℂ γ).slice n)
    (defect_natural (hZ.bc x.1) (hX.bc s) (spreadFiber Z ha f x) (.id ℂ) n p w).symm).trans
    ((motion_spread hZ ha f γ (defect hX s n p w)).trans
      (defect_natural (hZ.bc y.1) (hX.bc s) (spreadFiber Z ha f y) (.id ℂ) n p w))

include ha in
theorem defect_of_total [CharZero k]
    (v : (Z.B x.1 ℂ).slice n)
    (hv : ∃ w, (Z.fiberRestrict a ha x).B (.id ℂ) ℂ w = v.val)
    (γ : PathQ x y) (p : ℤ) :
    ((T).motionQ ℂ γ).slice n (defect hZ x.1 n p v) =
    defect hZ y.1 n p (((T).motionQ ℂ γ).slice n v) := by
  obtain ⟨X,hX,D,f,hf,-⟩ := (Z.restrict a ha).exists_snc
    (fun _ : Unit => (Z.restrict a ha).toTrivial) (fun _ => QP.trivial_proj k)
  let L : SNC k := ⟨X,hX,D,Z.restrict a ha,f,hf⟩
  obtain ⟨w,hw⟩ := hv
  have hy : ∃ z, (spreadFiber Z ha f x).B (.id ℂ) ℂ z = v.val :=
    compact_preimage_complex (L.bc s) (hZ.bc x.1) (Z.fiberRestrict a ha x)
      n v.val (DG.mem_slice.mp v.property) w hw
  obtain ⟨z,dz,ez⟩ := ((spreadFiber Z ha f x).B (.id ℂ) ℂ).lift_deg₀
    (DG.mem_slice.mp v.property) hy
  have e : ((spreadFiber Z ha f x).B (.id ℂ) ℂ).slice n ⟨z,dz⟩ = v := Subtype.ext ez
  subst v
  rw [motion_spread hZ ha f γ]
  exact defect_spread hZ ha hX f γ p _

include ha in
theorem defect_of_fixed [CharZero k] (hb : IsBouquet ((Sch.spec a).pt s))
    (v : (Z.B x.1 ℂ).slice n)
    (hv : ∀ γ : PathQ x x, ((T).motionQ ℂ γ).slice n v = v)
    (γ : PathQ x y) (p : ℤ) :
    ((T).motionQ ℂ γ).slice n (defect hZ x.1 n p v) =
    defect hZ y.1 n p (((T).motionQ ℂ γ).slice n v) := by
  have : TopologicalSpace.MetrizableSpace ((Sch.spec a).pt s) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace ((QP.spec a ha).space.pt s))
  exact defect_of_total hZ ha v
    ((T).single.exists_toFiber_fixed (a := x) (M := ℂ) (y := v.val) hb
      (fun γ => congrArg Subtype.val (hv γ))) γ p

end AbsoluteHodge.Bridge.Disk
