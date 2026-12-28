module
public import Bridge.RationalSpread
public import Bridge.LineDescent

/-! Matching the generic point of affine space with a point of the
principal open on the relative line, including the inverted denominator. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Polynomial OAI.NumberTheory.BirchSwinnertonDyer BSD Common

theorem curve_square {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (u : Parameters n →+* k[X]) (w : k[X] →+* K)
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hc : w.comp (algebraMap k k[X]) = algebraMap k K)
    {f : Parameters n} (hf : f ≠ 0) (x : Localization.Away f →+* K)
    (hx : x.comp (algebraMap (Parameters n) (Localization.Away f)) = w.comp u) :
    u f ≠ 0 ∧ ∃ y : (Sch.spec (punctured (u f))).pt (algebraMap k K),
      y.val.comp (Localization.awayMap u f) = x := by
  have huf := (map_ne_zero_iff u hu).mpr hf
  have h : IsUnit (w (u f)) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff w hw).mpr huf)
  let y : Localization.Away (u f) →+* K := IsLocalization.Away.lift (u f) h
  refine ⟨huf,⟨y,?_⟩,?_⟩
  · apply RingHom.ext
    intro z
    unfold punctured y
    rw [RingHom.comp_apply,RingHom.comp_apply,IsLocalization.Away.lift_eq]
    exact DFunLike.congr_fun hc z
  · change y.comp (Localization.awayMap u f) = x
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    rw [hx]
    apply RingHom.ext
    intro z
    unfold Localization.awayMap IsLocalization.Away.map y
    simp only [RingHom.comp_apply]
    rw [IsLocalization.map_eq,IsLocalization.Away.lift_eq]

end AbsoluteHodge.Bridge
