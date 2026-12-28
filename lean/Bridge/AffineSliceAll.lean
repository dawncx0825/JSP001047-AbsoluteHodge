module
public import Bridge.AffineRelative
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
public import OAI.NumberTheory.Transcendence.Geo.Affine.WLSliceProof
public import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Betti.RelVanishing
import OAI.NumberTheory.Transcendence.Geo.Betti.PathConnected
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! After fixing one connected embedding, the same affine source
detects every degree through m for every embedding. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti SFT

variable {K : Type} [Field K] [CharZero K] (s : K →+* ℂ)
    (X : SchFT K) [Smooth X.π] [IsQuasiProjective X.π]
    [PathConnectedSpace (X.pt (Sp.pt s))]


theorem uniform_slice {m : ℕ} (pos : 0 < m) (dim : ∀ x, m ≤ X.π.rdim x) :
    ∃ (Y : SchFT K) (f : Y ⟶ X), Smooth Y.π ∧ IsAffine Y.X ∧
      (∀ y, Y.π.rdim y = m) ∧ PathConnectedSpace (Y.pt (Sp.pt s)) ∧
      ∀ t : K →+* ℂ, (PathConnectedSpace (X.pt (Sp.pt t)) →
        PathConnectedSpace (Y.pt (Sp.pt t))) ∧
        ∀ i : ℤ, i ≤ m → Function.Injective (pullH ℚ (f.an (Sp.pt t)) i) := by
  obtain ⟨A,p,aff,sm,_,big,test⟩ := relative X
  have pc : PathConnectedSpace (A.pt (Sp.pt s)) := (test _).1 inferInstance
  have con : PreconnectedSpace A.X :=
    (A.π.denseRange_anSupport (Sp.pt s)).preconnectedSpace (A.π.anSupport (Sp.pt s)).continuous
  obtain ⟨a⟩ := (A.π.denseRange_anSupport (Sp.pt s)).nonempty_iff.mp
    (inferInstanceAs (Nonempty (A.pt (Sp.pt s))))
  have d (y : A.X) : A.π.rdim y = A.π.rdim a :=
    A.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace _ _
  have : IsQuasiProjective A.π := .of_affine _
  have cut : WeakLefschetz.StrongSlice := WeakLefschetz.StrongSlice.assemblyStep Resolution.assembled
    WeakLefschetz.Boundary.assembled
  obtain ⟨Y,g,_,closed,_,sy,dy,van⟩ := cut A _ d (ι := Empty) Empty.elim m
    ((dim _).trans (big a))
  have inj (t : K →+* ℂ) (i : ℤ) (hi : i ≤ m) :=
    ((relCohom_zero_iff (sub_add_cancel i 1)).mp (van t i hi)).2
  have connected (t : K →+* ℂ) (h : PathConnectedSpace (X.pt (Sp.pt t))) :
      PathConnectedSpace (Y.pt (Sp.pt t)) :=
    (pathConnectedSpace_iff_of_bijective_pull (g.an (Sp.pt t)) (A := ℚ)
      ⟨inj t 0 (by omega), ((relCohom_zero_iff rfl).mp (van t _ (by omega))).1⟩).mpr
        ((test _).1 h)
  refine ⟨Y,g ≫ p,sy,isAffine_of_isAffineHom g.hom,dy,connected s inferInstance,
    fun t => ⟨connected t,fun i hi => ?_⟩⟩
  rw [comp_an,pullH_comp]
  exact (inj t i hi).comp ((test _).2.2 i)

#print axioms uniform_slice
end AbsoluteHodge.Bridge.Affine
