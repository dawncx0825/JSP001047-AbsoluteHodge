module
public import Bridge.ProjectedChart

/-! The original target via pointed enlargement and component invariance. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open scoped BSD.Common.Analytic
open Disk
variable [CohomologyFiberLaws]

set_option maxHeartbeats 980000 in
set_option backward.isDefEq.respectTransparency false in
theorem isolation_of_frames (fix : FrameFixed) : DimensionIsolation := by
  intro n f Z h d hd
  apply slice_of_ring
  intro s J hJ p v hv hr
  let : Algebra.Smooth ℚ (Localization.Away f) :=
    Algebra.Smooth.comp ℚ (Parameters n) (Localization.Away f)
  obtain ⟨r,hR,hfr⟩ := hasFrame_local Z h (2*(p:ℤ)) (algebraMap ℚ ℂ) s
  obtain ⟨E,fin,σ,_,Q,x,hx,ρ,hρ,e⟩ := select_coordinates f s J r hR hJ
  let V := affineHall Q x hx
  exact @selected_algebraic V d σ _ Q (Algebra.id (Localization.Away Q))
    (inferInstanceAs (IsScalarTower E (Localization.Away Q) (Localization.Away Q)))
    (inferInstanceAs (Module.Finite (Localization.Away Q) (Localization.Away Q)))
    (inferInstanceAs (Algebra.Etale (Localization.Away Q) (Localization.Away Q)))
    n f Z h fix ρ hd s J e p (hfr ρ hρ) v hv hr

theorem lifts_of_frames (fix : FrameFixed) : HasLifts :=
  lifts_of_persistence Geo.Mixed.assembled
    (persistence_of_dimensions ObsGeom.dimension_frames (isolation_of_frames fix))

theorem absolute_of_frames (fix : FrameFixed) : JSP001047 :=
  absolute_of_lifts (lifts_of_frames fix)

end AbsoluteHodge.Bridge

