module
public import Bridge.OrbitRealProjective
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoEngine
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Pullbacks
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec

/-! The ambient variety need not be proper. Use its SNC model only
to compare the restriction; the slice itself is smooth projective. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {F : Farm} (G : TameFamily F) {W : Hall}

abbrev ambientBase (W : Hall) := G.S.baseChange (Sp.map (algebraMap ℚ W.A))
abbrev ambientCart (W : Hall) := G.S.cart (Sp.map (algebraMap ℚ W.A))

theorem compatible_host [Resolution] (W : Hall) : Compatible (single (ambientBase G W)) := by
  have := G.quasi
  obtain ⟨M,hM⟩ := Resolution.compactify G.S.π G.smooth
  have : IsProper M.π := IsProjective.isProper _
  have : IsSFT M.π := by constructor
  let D : SNC ℚ :=
    { bar := ⟨M.Y,M.π⟩
      Label := Fin M.n
      D := M.V
      snc := M.snc
      projective := hM
      U := G.S
      j := ⟨M.j,M.over⟩
      openImm := M.openImm
      range := M.range }
  exact (Compatible.single D).pull (Along.isCart_singleCart (ambientCart G W))

end AbsoluteHodge.Bridge.Disk.Projection
