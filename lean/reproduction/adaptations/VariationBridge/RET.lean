module
public import ComparisonBridge.Full
public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
import OAI.NumberTheory.Transcendence.Geo.RET.Proof

public section
theorem OAI.NumberTheory.Transcendence.Analytic.FiniteRET.assembled :
    OAI.NumberTheory.Transcendence.Analytic.FiniteRET :=
  @OAI.NumberTheory.Transcendence.Analytic.FiniteRET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.Connectivity.assembled)
    (@OAI.NumberTheory.Transcendence.Spread.BasicFacts.assembled.{0})
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
