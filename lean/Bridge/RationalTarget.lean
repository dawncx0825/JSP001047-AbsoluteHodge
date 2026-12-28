module
public import Bridge.RationalSlices
public import Bridge.MixedTarget

/-! Lift the specified class using persistence on rational affine families. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing ExtQ
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence Groups MumfordTate Cell
attribute [local instance 2000] IntermediateField.algebra'


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem lifts_of_rational_slices [ArchTheory] [HodgePolar] (h : RationalSlices) : HasLifts := by
  apply hasLifts_of_curves
  intro K _ _ _ _ k _ hd hr Y hs hp p t v hv
  obtain ⟨n,u,w,hu,hw,hc,hK⟩ := curve_parameters (↥k) K hd hr
  obtain ⟨f,hf,R,_,b,hb,j,_,hj,Z,hZ,⟨e⟩⟩ :=
    rational_spread hK (w.comp u) (hw.comp hu) Y hs hp
  obtain ⟨hg,y,hy⟩ := curve_square u w hu hw hc hf (j.comp b) hj
  let a := b.comp ((algebraMap (Parameters n) (Localization.Away f)).comp
    (algebraMap ℚ (Parameters n)))
  obtain ⟨l,z,hz,hl⟩ := sheet_mark hb hZ j a e t p v hv
  obtain ⟨X,hX,hP,g,hg',z',rfl⟩ := slice_preimage (Y := Y) (hs := hs) (hp := hp) h (Disk.restrict_proj b hb hZ)
    hg (Localization.awayMap u f) (r := k.val) y (j.comp b) hy
    (by rw [hj]; exact hw.comp hu) t p v l z hz hl
  exact ⟨X,hX,hP,g,hg',rational_to_hodge hX hP (u := k.val) (Cell.Along.single _ g hg') p t z' hv⟩

theorem mixed_rational_lifts (hmix : Geo.Mixed) (h : RationalSlices) : HasLifts := by
  let : ArchTheory := ArchTheory.assembledFromMixed hmix
  let : HodgePolar := HodgePolar.assembledFromMixed hmix
  exact lifts_of_rational_slices h

end AbsoluteHodge.Bridge
