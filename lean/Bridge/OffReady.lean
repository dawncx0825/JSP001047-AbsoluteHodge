module
public import Bridge.OffComponents
public import Bridge.OffProfileOne
public import Bridge.OffCorrection

/-! One moving logarithmic profile for all components and all lifts.
The inner radius strictly exceeds the off-mask bound. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk.Shore
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096

theorem Fiber.disjoint_components {R : Type} [CommRing R] (F : Fiber R)
    {K : Set (F.X.pt F.s)} (dis : Disjoint K F.bdry) :
    ∀ i, Disjoint K {z | z.val.support ∈ (F.M.D i).support} := by
  intro i
  refine dis.mono_right fun z hz => ?_
  change z.val.support ∉ range F.M.j.hom
  rw [F.M.range]
  exact fun h => h i hz

namespace PencilModel
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x
variable [CManifold ((A.alongFiber x).X.pt (A.alongFiber x).s)]
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    (L : Fiber.Mask (A.alongFiber x))

theorem component_profiles (P : M.Label → LogPole ((F₀).X.pt (F₀).s))
    (hp : ∀ i z, (P i).r z = 0 ↔ z.val.support ∈ (M.D i).support) :
    ∃ b c C : ℝ, 0 < b ∧ b < c ∧ 0 < C ∧
      ∀ᶠ y : ℝ in atTop, 0 < C/y ∧ C/y ≤ 1 ∧
        ∃ E : LogProfile (Real.exp (-b*y)) (C/y), E.δ = Real.exp (-c*y) ∧
          ∀ h : A.Q.C.Good x (Complex.I*y), L.OffComponents P (A.fixedMap x h) E.δ := by
  obtain ⟨d,pd,rate⟩ := A.component_rate x L P hp
  obtain ⟨c,pc,cd⟩ := exists_between pd
  obtain ⟨b,pb,bc⟩ := exists_between pc
  obtain ⟨C,pC,u⟩ := profile_exponential_one bc
  refine ⟨b,c,C,pb,bc,pC,?_⟩
  filter_upwards [u,rate,eventually_gt_atTop (0:ℝ)] with y profile decay py
  obtain ⟨lo,hi,E,e⟩ := profile
  refine ⟨lo,hi,E,e,fun h z hz => ?_⟩
  obtain ⟨i,v⟩ := decay h z hz
  refine ⟨i,lt_of_le_of_lt v ?_⟩
  rw [e]
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg cd) py)

#print axioms component_profiles
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
