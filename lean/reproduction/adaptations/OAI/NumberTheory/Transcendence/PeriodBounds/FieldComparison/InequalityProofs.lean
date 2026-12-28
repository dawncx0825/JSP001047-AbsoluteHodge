module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.FieldExhaustion
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorPrices
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.LimitComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Realization
import Bridge.Stock

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Stock.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Stock :=
  AbsoluteHodge.Bridge.stock

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CompatibleLocalPrices.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CompatibleLocalPrices :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CompatibleLocalPrices.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Stock.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.AdelicPriceExistence.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.AdelicPriceExistence :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.AdelicPriceExistence.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CompatibleLocalPrices.holds)
