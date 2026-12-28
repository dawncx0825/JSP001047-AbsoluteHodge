module
public import Bridge.ImaginaryTests
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Descent

/-! Absorb a prescribed number field in the constant field of a
pointed refinement, simultaneously with finite extra coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open OrbitFrame Isolate Disk

theorem with_constants (H : Hall) (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {ι : Type} [Finite ι] (x : ι → ℂ) :
    ∃ (D : Hall) (g : Pass D H), g.Pointed ∧ Function.Injective D.a ∧ L ≤ D.E ∧
      ∀ i, x i ∈ Set.range D.a := by
  let b := Module.finBasis ℚ L
  obtain ⟨D,g,hg,hi,hz⟩ := generic_pass H (Sum.elim (fun i => L.val (b i)) x)
  refine ⟨D,g,hg,hi,?_,fun i => hz (.inr i)⟩
  have hb (i) : L.val (b i) ∈ D.E := by
    obtain ⟨t,ht⟩ := hz (.inl i)
    have h : IsIntegral ℚ t := by
      apply (isIntegral_algHom_iff D.a.toRingHom.toRatAlgHom hi).mp
      change IsIntegral ℚ (D.a t)
      rw [ht]
      exact (Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map L.val
    obtain ⟨c,hc⟩ := Geometric.scalar D.geometric h.tower_top
    rw [← hc,D.a.commutes] at ht
    change (c : ℂ) = L.val (b i) at ht
    rw [← ht]; exact c.property
  intro z hz
  let u : L := ⟨z,hz⟩
  change L.val u ∈ D.E.toSubmodule
  rw [← b.sum_repr u,map_sum]
  apply Submodule.sum_mem
  intro i _
  change L.val.toLinearMap ((b.repr u) i • b i) ∈ D.E.toSubmodule
  rw [map_smul]
  exact D.E.toSubmodule.smul_mem _ (hb i)

end AbsoluteHodge.Bridge
