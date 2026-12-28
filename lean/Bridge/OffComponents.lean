module
public import Bridge.OffCoordinates
public import Bridge.OffProduct
public import Bridge.OffPigeon
public import Bridge.OffExpPole

/-! For each point outside the mask, at least one component pole is
exponentially small. The exponent is uniform over the fibers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk.Shore
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

theorem Fiber.joint {R : Type} [CommRing R] (F : Fiber R) [CManifold (F.X.pt F.s)]
    (P : F.M.Label → LogPole (F.X.pt F.s))
    (hp : ∀ i x, (P i).r x = 0 ↔ x.val.support ∈ (F.M.D i).support) :
    ∃ Q : LogPole (F.X.pt F.s), (∀ x, Q.r x = 0 ↔ x ∈ F.bdry) ∧
      ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, 0 < y →
        ∀ x, Q.r x ≤ Real.exp (-c*y) → ∃ i, (P i).r x ≤ Real.exp (-d*y) := by
  letI := F.M.ft
  obtain ⟨Q,e⟩ := LogPole.finite_product P Finset.univ
  refine ⟨Q,fun x => ?_,fun c pc => ?_⟩
  · change Q.r x = 0 ↔ x.val.support ∉ range F.M.j.hom
    rw [e,F.M.range]
    change _ ↔ ¬ ∀ i, x.val.support ∉ (F.M.D i).support
    simp only [Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,hp,not_forall,not_not]
  · refine ⟨c / ((Fintype.card F.M.Label:ℝ)+1),by positivity,fun y py x h => ?_⟩
    rw [e] at h
    exact Off.small_factor (fun i => (P i).r x) pc py h

namespace PencilModel
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x
variable [CManifold ((A.alongFiber x).X.pt (A.alongFiber x).s)]
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    (L : Fiber.Mask (A.alongFiber x))

theorem component_rate (P : M.Label → LogPole ((F₀).X.pt (F₀).s))
    (hp : ∀ i z, (P i).r z = 0 ↔ z.val.support ∈ (M.D i).support) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ y : ℝ in atTop, ∀ h : A.Q.C.Good x (Complex.I*y),
      ∀ p : A.moving x (Complex.I*y), A.fixedMap x h p ∉ L.U →
        ∃ i, (P i).r ((F₀).down.an (F₀).s (A.fixedMap x h p)) ≤ Real.exp (-d*y) := by
  obtain ⟨Q,hQ,b⟩ := (F₀).joint P hp
  obtain ⟨c,pc,u⟩ := A.off_exponential x L Q hQ
  obtain ⟨d,pd,v⟩ := b c pc
  refine ⟨d,pd,?_⟩
  filter_upwards [u,eventually_gt_atTop (0:ℝ)] with y hy py h p o
  exact v y py _ (hy h p o)

theorem component_exponential (hM : Components M) :
    ∃ P : M.Label → LogPole ((F₀).X.pt (F₀).s),
      (∀ i, HasEquation (P i).r) ∧
      (∀ i z, (P i).r z = 0 ↔ z.val.support ∈ (M.D i).support) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ y : ℝ in atTop, ∀ h : A.Q.C.Good x (Complex.I*y),
        ∀ p : A.moving x (Complex.I*y), A.fixedMap x h p ∉ L.U →
          ∃ i, (P i).r ((F₀).down.an (F₀).s (A.fixedMap x h p)) ≤ Real.exp (-d*y) := by
  obtain ⟨P,eq,zero⟩ := (F₀).component_poles hM
  exact ⟨P,eq,zero,A.component_rate x L P zero⟩

#print axioms component_exponential
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
