module
public import Bridge.K1Primary
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ClippingEstimates

/-! Uniform clipping is a theorem in the original arithmetic geometry. -/
public section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Filter
open Schanuel.MovingFlags Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.Circuit
open FourierGates HodgeBounds.DiagramBounds Seating Arena VolumeComparison

theorem uniform_clip [Arena.Facts] : Visor.Uniform :=
  Visor.Result.of_prerequisites.{1,1,1}.uniform

theorem measured_circuits [Digit] [OriginalSpaceLaws] [Arena.Facts]
    [FieldComparison.CentroidCosts]
    {I ι : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ι → Hour V I}
    {u : Ultrafilter ι} {k : LogScale u} {t : Therm}
    {sees : Choices a U → EvaluationWindow a → Prop} {α : ℝ}
    (h : Measured k t sees α) : Circuits k t sees α :=
  circuits_of_measurements uniform_clip h

end AbsoluteHodge.Bridge.K1
