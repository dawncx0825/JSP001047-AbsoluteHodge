module
public import Bridge.InfinityLift
public import Bridge.CuspPencil

/-! Relative cohomology of the divisor at infinity and its transverse base locus. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence MumfordTate.M Betti
set_option maxHeartbeats 1200000

open SFT
theorem infinity_slice {K : Type} [Field K] (s : K →+* ℂ) {D B U : SchFT K}
    (i : B ⟶ D) (j : U ⟶ D) [IsAffine U.X] (m : ℕ) (h : PDPair i j m) :
    Surjective (pullH ℚ (i.an (Sp.pt s)) (m-2 : ℤ)) ∧
    Injective (pullH ℚ (i.an (Sp.pt s)) ((m:ℤ)+1-2)) := by
  have := WeakLefschetz.Compact.assembled s i j m h ((m:ℤ)+1-2) (by omega)
  constructor
  · intro x
    exact (exact_pullH_δH ℚ _ (show (m:ℤ)-2+1 = m+1-2 by omega) x).mp (Subsingleton.elim ..)
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (exact_πH_pullH ℚ _ _ x).mp hx
    rw [Subsingleton.elim y 0,map_zero]

#print axioms infinity_slice
end AbsoluteHodge.Bridge.Affine.Pencil
