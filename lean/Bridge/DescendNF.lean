module
public import Bridge.Spread
public import Bridge.Unconditional
public import Mathlib.NumberTheory.NumberField.Basic

/-! Descent of a smooth projective scheme to a number field. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open OAI.NumberTheory.Transcendence

theorem descend_nf (Z : SchFT qbar) (hs : Smooth Z.π) (hp : IsProjective Z.π) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (u : K →+* qbar) (Y : SchFT K),
      Smooth Y.π ∧ IsProjective Y.π ∧
      ∃ f : Cell.Along (Cell.single Z) (Cell.single Y) (Sp.map u), f.IsCart := by
  obtain ⟨i,V,hV,⟨e⟩⟩ := (Plate.Spread.proj (RingNet.finFieldNet ℚ qbar)
    (asQP Z hs hp) (asQP_proj Z hs hp)).exists
  let u := i.field.val.toRingHom
  let Y : QP i.field := V
  obtain ⟨g,hg⟩ := spread_pullback Z hs hp Y u e
  exact ⟨i.field,_,@NumberField.mk _ _ inferInstance i.finite,u,asSFT Y,Y.smooth,
    asSFT_projective Y hV,Cell.Along.single _ g hg.w,Cell.Along.isCart_single _ g hg.w hg⟩

end AbsoluteHodge.Bridge
