module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RLimit
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.MCorner

/-! The local CDK input. These assembly steps follow
OAI.NumberTheory.Transcendence.Proofs.PeriodComparison, lines 1383–1405. -/

public section
namespace AbsoluteHodge
open OAI.NumberTheory.Transcendence.MumfordTate.Spec

theorem local_cdk : LocalCDK :=
  LocalCDK.assemblyStep CornerExtension.assemblyStep
    (@CornerBound.assemblyStep (RayTheorem.assemblyStep RayControl.assemblyStep))

end AbsoluteHodge
