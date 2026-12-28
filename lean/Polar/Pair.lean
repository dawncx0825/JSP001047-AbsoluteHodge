module
public import Polar.Dyadic

/-! An actual pairing of realizations to the tensor unit supplies both
the filtration bound and the simultaneous dyadic isometry law. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter
open scoped Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
  {l : Filter (GalAbs ℚ)}

/-- Use the Galois and filtration fields of the same realization pairing. -/
def ofPair (hl : 𝓝 1 ≤ l) (D : V ≃ₗ[ℚ] Dual ℚ V)
    (hD : X.Pair X Rzn.unit D.toLinearMap l)
    : Duality X where
  form := D
  orth := by
    intro x hx y hy
    have h : ext₂ ℂ D.toLinearMap x y ∈ Rzn.unit.F (0+1) :=
      hD.mh.f _ _ _ hx _ hy
    have h1 : Rzn.unit.F (0+1) = ⊥ := by
      simp [Rzn.F, unit_H, Hodge.tate, Hodge.spot]
    rw [h1, Submodule.mem_bot] at h
    rw [extended_apply, h, map_zero]
  iso := by
    filter_upwards [hD.gal.filter_mono hl] with g hg u v
    simpa only [extended_apply, unit_ρ, Module.End.one_apply] using
      congrArg (aug ℚ_[2]) (hg u v)

end AbsoluteHodge.Polar
