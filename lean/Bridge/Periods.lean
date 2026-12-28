module
public import Bridge.HolMap
public import PeriodBridge.CutProof

/-! No comparison hypothesis remains in the map of Hodge filtrations. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open AbsoluteHodge.Polar

variable {K : Type} [Field K] (X : SchFT K) (hs : Smooth X.π)
    (hp : IsProjective X.π) (b : K →+* Qbar) (p : ℕ)
local notation "Z" => asQP X hs hp
local notation "m" => (2*(p:ℤ))

theorem projective_filtered_periods : FilteredPeriods X hs hp b p := by
  letI : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  exact transfer_periods X hs hp b p (schemeTransfer X hs hp (arch b) p)

theorem projective_cell_finite
    (v : (Cell.single X).HB (Sp.pt (arch b)) ℚ m)
    (hv : (Cell.single X).castB (Sp.pt (arch b)) m ℚ ℂ v ∈
      (Cell.single X).F (arch b) m p) :
    geometricOrbitFinite (Z) b p ((cellBetti X hs hp (arch b) ℚ m).symm v) :=
  cell_finite X hs hp b p (projective_filtered_periods X hs hp b p) v hv

end AbsoluteHodge.Bridge
