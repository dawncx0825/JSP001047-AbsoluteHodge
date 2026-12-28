module
public import Bridge.RelativeSectors
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Disk.Layers.Front Topology
variable {W H : Hall} {C : Cage W} {D : Cage H} {F : Pass H W} {r : ℕ}
open Function.Periodic
variable {S : D.TangentialMarking} {T : C.TangentialMarking} {k : Pass D.W C.W}
    {I : Type} [DecidableEq I] [Fintype I]

theorem Follows.mon (b : Follows S T F r k) (V : ArithmeticSystem 2 C.W I) :
    S.mon (V.pull k) = (T.mon V)^r := by
  have := (invQParam_tendsto zero_lt_one).neBot
  have step : Tendsto (fun z => z + 1) (comap Complex.im atTop) (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simp [Function.comp_def]
    exact tendsto_comap
  obtain ⟨z,⟨h,h',e⟩,-,-,e'⟩ :=
    ((b H.zero).and (step.eventually (b H.zero))).exists
  obtain ⟨_,_,eq⟩ := shift_power T V h' r
  rw [S.mon_shift _ h,ArithmeticSystem.pull_shift,← eq]
  rw [add_mul,one_mul] at e'
  congr 1

theorem Follows.nil (b : Follows S T F r k) (V : HodgeSystem 2 C.W I)
    (hr : IsNilpotent (((T.mon V.toArithmeticSystem)^r).val - 1)) :
    IsNilpotent (S.monC (V.pull k) - 1) := by
  rw [← b.mon] at hr
  have hn := (nil_rat (S.mon (V.toArithmeticSystem.pull k)) 1).mp (by rwa [pow_one])
  rw [pow_one] at hn
  exact hn

#print axioms Follows.mon
#print axioms Follows.nil
end AbsoluteHodge.Bridge.Affine.Pencil
