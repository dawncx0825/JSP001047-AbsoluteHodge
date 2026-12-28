module
public import Bridge.OrbitRealComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology
public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange

/-! A single principal open through the specified complex point suffices
for a de Rham frame, and the frame remains available after further
base change through that open. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
attribute [local instance] Cell.HBFinite.assembled

variable {R : Type} [CommRing R] (Y : QP R) (hY : Y.Proj) (i : ℤ)

include hY in
theorem geometric_source : PeriodBounds.GeometricFamilies.Source (Cell.single (asSFT Y)) := by
  have : Smooth (asSFT Y).π := Y.smooth
  have : IsProjective (asSFT Y).π := asSFT_projective Y hY
  exact Or.inl ⟨SnPair.compact (asSFT Y),rfl⟩

def HasFrame : Prop :=
  ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R ((Cell.single (asSFT Y)).HN i))

variable [CohomologyFiberLaws] {K : Type} [Field K] [Algebra K R] [Algebra.Smooth K R]

include hY in
theorem hasFrame_local (σ : K →+* ℂ) (s : R →+* ℂ) :
    ∃ r, s r ≠ 0 ∧ ∀ {B : Type} [CommRing B] (f : R →+* B), IsUnit (f r) →
      HasFrame (Y.bc f) i := by
  let C := Cell.single (asSFT Y)
  have h := CohomologyFiberLaws.bundle σ (geometric_source Y hY).compatible i
  let b := Module.finBasis ℚ (C.HB (Sp.pt s) ℚ i)
  obtain ⟨r,hr,hb⟩ := h.local_basis s b
  refine ⟨r,hr,?_⟩
  intro B _ f hf
  let u : Cell.Along (Cell.single (asSFT (Y.bc f))) C (Sp.map f) :=
    Cell.Along.single _ (Y.space.bcProj f) (Y.space.isPullback_bc f).w
  have hu : u.IsCart := Cell.Along.isCart_single _ _ _ (Y.space.isPullback_bc f)
  exact ⟨_,hb hu hf⟩

end AbsoluteHodge.Bridge.Disk
