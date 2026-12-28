module
public import Bridge.SharpAmbient
import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCompare
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Groups Matrix RankTest.Tate Betti Disk Disk.Shore
attribute [local instance] AnRegular.assembled Poincare.assembled
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {i : ℤ}
    (b : Marking W I (Cell.single M.U) i) (e : i = (M.d : ℤ))
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "V₀" => A.Q.R.tensor (HodgeSystem.tate 2 A.Q.C.W a)
local notation "U₀" => Fin A.Q.rank × Unit

local notation "D₀" => A.Q.H
local notation "T₀" => A.Q.T
local notation "C₀" => A.Q.C


structure NearSpecial (sp : Before (i := i) A) (z : ℂ) : Prop where
  good : (C₀).Good (D₀).zero z
  ambient : ∀ v, Restricted A.Q.arrow A.Q.m (C₀).W.zero v →
    ∃ w, sp (pullH ℚ (subVal (S₀).special) i w) = v
  fixed : ∀ v, ((T₀).mon (V₀).toArithmeticSystem).val *ᵥ sp v = sp v

theorem tube_extension (F : Fiber W.A) (d : ℤ) : Nonempty (Nearby.Extension F.special d) := by
  let := Tautness.assemblyStep
  exact Nearby.extension (F.total.bettiRegular F.s)
    (F.closed_regular F.bigOpen.isOpen.isClosed_compl)
    (F.total.mvFinite F.s) (F.closed_finite F.bigOpen.isOpen.isClosed_compl) _

theorem specialize_near (N : Nearby.Extension (overMark M W.zero).special M.d) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ sector r,
      ∃ hx : portion A.Q.main (tubeDomain A N) (A.Q.C.W.loc (A.Q.T.atZ A.Q.H.zero z)),
      NearSpecial A (specializeAt A N (x := A.Q.T.atZ A.Q.H.zero z) hx) z := by
  obtain ⟨r,pos,small,hd⟩ := covered A N
  refine ⟨r,pos,fun z hz => ?_⟩
  have good : (C₀).Good (D₀).zero z := lt_of_lt_of_le hz small
  exact ⟨hd z hz,good,specialize_ambient A N (x := (T₀).atZ (D₀).zero z) (hd z hz)
    (((T₀).base _ _ good).trans (D₀).loc_zero),specialize_fixed A N pos small hd hz⟩

include e in
theorem betti_at_boundary :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ sector r,
      ∃ sp : Before (i := i) A, NearSpecial A sp z := by
  subst i
  obtain ⟨N⟩ := tube_extension (S₀) M.d
  obtain ⟨r,pos,near⟩ := specialize_near A N
  refine ⟨r,pos,fun z hz => ?_⟩
  obtain ⟨hx,h⟩ := near z hz
  exact ⟨_,h⟩

theorem NearSpecial.kernel {sp : Before (i := i) A} {z : ℂ} (h : NearSpecial A sp z)
    (zero : LinearMap.ker sp ≤ LinearMap.range (pullH ℚ (subVal (S₀).special) i)) :
    LinearMap.ker (projectSpecial A sp) ≤ LinearMap.range (pullH ℚ (subVal (S₀).special) i) := by
  intro x hx
  obtain ⟨w,hw⟩ := h.ambient (sp x) ((A.B.ker _ _).mp hx)
  have k := zero (show x - pullH ℚ (subVal (S₀).special) i w ∈ LinearMap.ker sp by
    rw [LinearMap.mem_ker,map_sub,hw,sub_self])
  simpa only [sub_add_cancel] using Submodule.add_mem _ k
    (LinearMap.mem_range_self (pullH ℚ (subVal (S₀).special) i) w)

#print axioms tube_extension
#print axioms specialize_near
#print axioms betti_at_boundary
#print axioms NearSpecial.kernel
end AbsoluteHodge.Bridge.Affine.Pencil
