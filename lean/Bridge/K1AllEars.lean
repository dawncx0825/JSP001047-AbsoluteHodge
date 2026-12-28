module
public import Bridge.K1Norm
public import Bridge.GridPost
import Bridge.K1Inputs

/-! Every survey allowed by arithmetic specialization has a quiet evaluation.
The survey may use its own policy, packet, grid range and lift of the embedding. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open SchwarzBounds LimitStates MarkedSystems PP DiagramBounds
attribute [local instance] FieldComparison.CentroidCosts.holds JointSelection.of_prerequisites
  Arena.Facts.holds StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock
  OriginalSpaceLaws.holds flag_optics array_recovery
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
variable [Digit] {V : Chapel} {Z : Type} {a : ℕ → Hour V Z}
    {u U : Ultrafilter ℕ} {k : LogScale u} {E : ArchCharts V} {α : ℝ}
    {big : ∀ i, 2 ≤ k.height i}

theorem ear_profiled (chosen : Digit.val = 2 ∨ Digit.val = 5)
    {m : Choices a U} {x : EvaluationWindow a}
    (h : seesEar (k := k) big Therm.front E m x) :
    Profiled k Therm.front x := by
  obtain ⟨s,W,⟨_,N,_,g,hp⟩,rfl⟩ := h
  let T := thermal_survey chosen big s
  have van : T.B.VanishingBatch := inferInstance
  refine ⟨⟨van⟩,fun j => ⟨(E j).cp W,?_,fun _ _ _ => rfl⟩⟩
  exact (norm_estimate T g (V.f j).punctured (hp j)).1.good

theorem ear_bounds (chosen : Digit.val = 2 ∨ Digit.val = 5)
    {m : Choices a U} {x : EvaluationWindow a}
    (h : seesEar (k := k) big Therm.front E m x) (j : V.J) :
    ProfileBounds (B := asBatch k x.arch) (P := (V.f j).P) (I := V.RankI j) k Therm.front (fun i => x.motifs i j) := by
  obtain ⟨s,W,⟨_,N,_,g,hp⟩,rfl⟩ := h
  exact (norm_estimate (thermal_survey chosen big s) g (V.f j).punctured (hp j)).2

theorem edged_of_measured [Finite Z] (free : (U : Filter ℕ) ≤ atTop)
    (chosen : Digit.val = 2 ∨ Digit.val = 5) {sees : Choices a U → EvaluationWindow a → Prop}
    (sub : ∀ m x, sees m x → seesEar (k := k) big Therm.front E m x)
    (h : Post.Measured k Therm.front sees α) :
    Edged k Therm.front α sees := by
  refine Post.edged (tickets a free) k Therm.front sees big ?_ ?_
    (Post.of_probes _ _ _ _ (Post.probes_of_jobs _ _ _ free (Post.preparation_of_circuits _ _ _
      (Post.circuits_of_measurements uniform_clip h))))
  · exact sub_nonneg.mpr Therm.front_lt.le
  · exact fun m x hx => (ear_profiled chosen (sub m x hx)).quiet big

#print axioms ear_profiled
#print axioms ear_bounds
#print axioms edged_of_measured
end AbsoluteHodge.Bridge.K1
