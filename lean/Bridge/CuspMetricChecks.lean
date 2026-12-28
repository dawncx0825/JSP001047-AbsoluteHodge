module
public import Bridge.CuspMetricLow
public import Bridge.RelativeComparison
public import Bridge.OrbitRealPowerDisk

/-! Test the actual specialization columns on smooth fibres of the pencil. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Puiseux
open Disk Disk.Shore
set_option maxHeartbeats 1800000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {X : HodgeSystem 2 H (I × Unit)} {V : HodgeSystem 2 C.W J}
    {D : Matrix J (I × Unit) ℚ}

local notation "Dℂ" => D.map (algebraMap ℚ ℂ)

theorem limitChecks_of_metric (pol : V.IntegralVariation 0)
    (nil : IsNilpotent (T.monC V - 1))
    (fixed : (T.mon V.toArithmeticSystem).val * D = D)
    (hW : MetricWeights (X.dual.fiber H.zero) pol.polar.choose (T.flag V H.zero) Dℂ)
    (hF : ∀ x, Function.Injective (H.loc x) →
      MetricFlags (X.dual.fiber x) pol.polar.choose (T.flag V x) Dℂ) :
    LimitChecks X T V D := by
  have fix : T.monC V * Dℂ = Dℂ := by
    rw [Cage.TangentialMarking.monC,← Matrix.map_mul,fixed]
  obtain ⟨U,h⟩ := tune T pol nil
  refine ⟨negative_of_metric (Layers.Front.plane_disk T pol H.zero) (h.limit H.zero) fix hW,?_⟩
  intro x hx
  refine ⟨_,?_,approaches_of_metric (Layers.Front.plane_disk T pol x)
    (h.limit x) fix (hF x hx)⟩
  simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

theorem limitChecks_of_weak_metric (pol : V.IntegralVariation 0)
    (nil : IsNilpotent (T.monC V - 1))
    (fixed : (T.mon V.toArithmeticSystem).val * D = D)
    (hW : WeakMetricWeights (X.dual.fiber H.zero) pol.polar.choose (T.flag V H.zero) Dℂ)
    (hF : ∀ x, Function.Injective (H.loc x) →
      MetricFlags (X.dual.fiber x) pol.polar.choose (T.flag V x) Dℂ) :
    LimitChecks X T V D := by
  have fix : T.monC V * Dℂ = Dℂ := by
    rw [Cage.TangentialMarking.monC,← Matrix.map_mul,fixed]
  obtain ⟨U,h⟩ := tune T pol nil
  refine ⟨negative_of_weak_metric (Layers.Front.plane_disk T pol H.zero) (h.limit H.zero) hW,?_⟩
  intro x hx
  refine ⟨_,?_,approaches_of_metric (Layers.Front.plane_disk T pol x)
    (h.limit x) fix (hF x hx)⟩
  simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

#print axioms limitChecks_of_metric
#print axioms limitChecks_of_weak_metric
end AbsoluteHodge.Bridge.Affine.Pencil
