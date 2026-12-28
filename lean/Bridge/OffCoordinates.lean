module
public import Bridge.SeedCylinders
public import Bridge.CuspPowerDetector

/-! Each individual component in the original single-boundary construction
and all its successive cylinders is a pulled-back coordinate hyperplane. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits ProjectiveLine Set
open OAI.NumberTheory.Transcendence IteratedPeriods Geo Analytic Form
open Disk.Shore
set_option maxHeartbeats 1650000

variable {R : Type} [CommRing R] (M : AffineCompactification R)

def Components : Prop :=
  ∀ i : M.Label, ∃ (ι : Type) (_ : Finite ι) (e : M.bar.X ⟶ PSpace ι) (j : ι),
    ∀ x, e x ∈ PSpace.chart j ↔ x ∉ (M.D i).support

theorem components_one (h : Subsingleton M.Label) : Components M := by
  intro i
  obtain ⟨ι,fin,e,j,_,he⟩ := M.hyperplane
  refine ⟨ι,fin,e,j,fun x => ?_⟩
  rw [he,M.range]
  exact ⟨fun q => q i,fun q k => (h.elim i k) ▸ q⟩

theorem components_more (h : Components M) : Components (compact M) := by
  intro k
  change M.Label ⊕ Fin 2 at k
  rcases k with i|i
  · obtain ⟨ι,fin,e,j,he⟩ := h i
    refine ⟨ι,fin,ProjectiveLine.π M.bar.X ≫ e,j,fun x => ?_⟩
    change e (ProjectiveLine.π M.bar.X x) ∈ PSpace.chart j ↔
      x ∉ ((M.D i).comap (ProjectiveLine.π M.bar.X)).support
    rw [Scheme.IdealSheafData.support_comap,he]
    rfl
  · obtain ⟨j,hj⟩ : ∃ j : Fin 2, i ≠ j := exists_ne i |>.imp fun _ h => h.symm
    refine ⟨Fin 2,inferInstance,(prod.snd : ProjectiveLine M.bar.X ⟶ PSpace (Fin 2)),j,
      fun x => ?_⟩
    exact (notMem_centerIdeal_iff x hj).symm

theorem components_cylinders (h : Subsingleton M.Label) (k : ℕ) :
    Components (RankTest.Tate.CompactRow.cylinders M k) := by
  induction k with
  | zero => exact components_one M h
  | succ k ih => exact components_more _ ih

namespace Fiber
variable (F : Fiber R) [CManifold (F.X.pt F.s)]

theorem component_poles (h : Components F.M) :
    ∃ P : F.M.Label → LogPole (F.X.pt F.s),
      (∀ i, HasEquation (P i).r) ∧
      ∀ i x, (P i).r x = 0 ↔ x.val.support ∈ (F.M.D i).support := by
  have step (i : F.M.Label) : ∃ P : LogPole (F.X.pt F.s),
      HasEquation P.r ∧ ∀ x, P.r x = 0 ↔ x.val.support ∈ (F.M.D i).support := by
    obtain ⟨ι,fin,e,j,he⟩ := h i
    letI := Fintype.ofFinite ι
    let f : F.X.pt F.s → CP ι := fun x => e.pt x.val
    have hf : ∀ x, HolAt f x := fun x => (e.regAt_pt _).comp regAt_subtype_val
    refine ⟨(Hyperplane.pole j).pull f hf,(Hyperplane.equation j).comp hf,fun x => ?_⟩
    change Hyperplane.weight j (e.pt x.val) = 0 ↔ _
    rw [← not_ne_iff,Hyperplane.weight_iff,PSpace.inChart_iff,Scheme.pt.support_pt,he,not_not]
  choose P eq zero using step
  exact ⟨P,eq,zero⟩

#print axioms component_poles
#print axioms components_cylinders
end Fiber
end AbsoluteHodge.Bridge.Affine.Pencil
