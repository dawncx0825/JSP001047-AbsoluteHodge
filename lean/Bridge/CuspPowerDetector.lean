module
public import Bridge.CuspFiberPole
public import Bridge.CuspLogSupport

/-! A local holomorphic coordinate controls the defining function at
the boundary. The condition is invariant under holomorphic pullback. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry PSpace OAI.NumberTheory.Transcendence Analytic Geo
open Filter Set Topology
set_option maxHeartbeats 2500000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [TopologicalSpace Y] [Plots Y] [CManifold Y]

def HasEquation (r : X → ℝ) : Prop :=
  ∀ x, r x = 0 → ∃ f : X → ℂ,
    ∀ᶠ y in 𝓝 x, HolAt f y ∧ (f y = 0 ↔ r y = 0) ∧ ‖f y‖^4 ≤ r y

theorem HasEquation.comp {r : X → ℝ} (h : HasEquation r)
    {g : Y → X} (hg : ∀ y, HolAt g y) : HasEquation (r ∘ g) := by
  intro x hx
  obtain ⟨f,hf⟩ := h _ hx
  exact ⟨f ∘ g,((hg x).continuousAt.eventually hf).mono fun y hy =>
    ⟨hy.1.comp (hg y),hy.2⟩⟩

theorem Hyperplane.equation {ι : Type} [Fintype ι] (i : ι) : HasEquation (weight i) := by
  intro x hx
  obtain ⟨j,hj⟩ := exists_inChart x
  let f : CP ι → ℂ := fun z => normVec j z i
  have hf (y : CP ι) (hy : InChart y j) : HolAt f y := (CP.regAt_normVec hy).apply i
  have e (y : CP ι) (hy : InChart y j) : weight i y = ‖f y‖^2 * weight j y := by
    rw [scale_weight i hy,Complex.sq_norm]
  have z (y : CP ι) (hy : InChart y j) : f y = 0 ↔ weight i y = 0 := by
    rw [e y hy,mul_eq_zero,or_iff_left (weight_pos hy).ne',sq_eq_zero_iff,norm_eq_zero]
  have c : ContinuousAt (weight j) x := ((smooth j x).re).continuousAt
  have q : ‖f x‖^2 < weight j x := by simpa [(z x hj).mpr hx] using weight_pos hj
  refine ⟨f,?_⟩
  filter_upwards [CP.eventually_inChart hj,
    ((hf x hj).continuousAt.norm.pow 2).eventually_lt c q] with y hy h
  refine ⟨hf y hy,z y hy,?_⟩
  rw [e y hy,show (4:ℕ)=2+2 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_left h.le (sq_nonneg _)

end AbsoluteHodge.Bridge.Disk.Shore

namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence Geo Analytic Form
open Disk.Shore
set_option maxHeartbeats 2600000
variable {A : Type} [CommRing A] (F : Fiber A) [CManifold (F.X.pt F.s)]

theorem pole_equation_exists :
    ∃ P : LogPole (F.X.pt F.s), HasEquation P.r ∧ ∀ x, P.r x = 0 ↔ x ∈ F.bdry := by
  obtain ⟨ι,hi,e,j,_,he⟩ := F.M.hyperplane
  letI := Fintype.ofFinite ι
  let f : F.X.pt F.s → CP ι := fun x => e.pt x.val
  have hf : ∀ x, HolAt f x := fun x => (e.regAt_pt _).comp regAt_subtype_val
  refine ⟨(Hyperplane.pole j).pull f hf,(Hyperplane.equation j).comp hf,fun x => ?_⟩
  change Hyperplane.weight j (e.pt x.val) = 0 ↔ x.val.support ∉ F.U
  rw [← not_ne_iff,Hyperplane.weight_iff,PSpace.inChart_iff,Scheme.pt.support_pt,he]
  rfl

#print axioms pole_equation_exists
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber
