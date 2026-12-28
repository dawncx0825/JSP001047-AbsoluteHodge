module
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stabilization
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Action
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Interchange
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume
public import OAI.NumberTheory.Transcendence.Schanuel.Window.ModeTail

public section
namespace OAI.NumberTheory.Transcendence.Schanuel

theorem Circuit.Stabilize.holds.{«u», «v»} :
    Circuit.Stabilize.{«u», «v»} :=
  @Circuit.Stabilize.of_estimates.{«u», «v»}

theorem Presentation.Kit.holds :
    Presentation.Kit :=
  @Presentation.Kit.of_estimates

theorem Presentation.Totals.holds :
    Presentation.Totals :=
  @Presentation.Totals.of_estimates

theorem Presentation.Sound.holds :
    Presentation.Sound :=
  @Presentation.Sound.of_estimates
    (@Presentation.Kit.holds)
    (@Presentation.Totals.holds)

theorem Presentation.HasInterchange.holds :
    Presentation.HasInterchange :=
  @Presentation.HasInterchange.of_estimates
    (@Presentation.Totals.holds)

theorem Presentation.HasCellAction.holds :
    Presentation.HasCellAction :=
  @Presentation.HasCellAction.of_estimates
    (@Presentation.HasInterchange.holds)

theorem Window.Supports.holds :
    Window.Supports :=
  @Window.Supports.of_estimates
    (@Presentation.HasInterchange.holds)

end OAI.NumberTheory.Transcendence.Schanuel
