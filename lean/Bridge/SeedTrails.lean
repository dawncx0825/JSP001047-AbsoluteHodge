module
public import Bridge.SeedLaunch
public import Bridge.SeedTwins
public import Bridge.SeedWindows

/-! Two-sheet arithmetic approximation with an arbitrary prescribed
transcendental coordinate. Both statements have the upstream quantifiers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem launch : Launch := launch_of_twins window_complex twins

theorem trails : Trails := trails_of_launch launch fly

end AbsoluteHodge.Bridge
