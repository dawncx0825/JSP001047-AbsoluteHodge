module
public import Polar.Primitive
public import Polar.Cup
public import Polar.CommonKernel
public import Polar.Fubini

/-! For the common kernel of all ambient degree-two classes, no rational
normalization of the Fubini–Study form is needed. -/
public section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory AlgebraicGeometry
open scoped Topology Common.Analytic

variable {R : Type} [CommRing R] {X Y : QP R} (i : X ⟶ Y) (b : R →+* Qbar) (p : ℕ)

theorem common_primitive (g : Kahler (X.scene (arch b)))
    (a : (Y.B (arch b) ℂ).slice 2)
    (he : ∀ x : (X.scene (arch b)).dR.H,
      (X.scene (arch b)).per (g.LHom.H x) =
      bCup (X.pt (arch b)) ℂ (bPull (i.cont (arch b)) ℂ a.val)
        ((X.scene (arch b)).per x))
    {y} (hy : y ∈ commonKernel (ambientCup i b p))
    (u) (hu : (X.scene (arch b)).per u = (inflateN (X.pt (arch b)) ℂ (2*(p:ℤ)) y).val) :
    g.LHom.H u = 0 := by
  obtain ⟨z, rfl⟩ := (Y.inflateN_bijective ℂ (arch b) 2).surjective a
  have hz := ambientCup_complex i b p z y
  rw [mem_commonKernel.mp hy z, map_zero] at hz
  apply (X.scene (arch b)).per_bijective.injective
  rw [he, hu, map_zero]
  exact hz.symm

theorem common_orbit (hp : X.Proj) (hd : X.Dim (2*p))
    (rule : Contractions (weightZero X b p))
    (g : Kahler (X.scene (arch b))) (a : (Y.B (arch b) ℂ).slice 2)
    (he : ∀ x : (X.scene (arch b)).dR.H,
      (X.scene (arch b)).per (g.LHom.H x) =
      bCup (X.pt (arch b)) ℂ (bPull (i.cont (arch b)) ℂ a.val)
        ((X.scene (arch b)).per x))
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p)
    (hv0 : ∀ z, ambientCup i b p z v = 0) :
    (Set.range (fun σ : fixer b => (weightZero X b p).ρ σ.val (emb ℚ_[2] v))).Finite := by
  have := hp
  apply finite_of_local (acts_weightZero X b p)
  refine (middleDuality X b p hp hd).fixed_in rule v (hodge_weightZero X b p hv)
    (commonKernel (ambientCup i b p))
    (orbit_diff_mem_commonKernel (nhds_le_seat b) (ambientCup_pair i b p) hv0) ?_
  intro y hy h0 hc hn
  exact primitive_test X b p hp hd g y h0 hc hn
    (common_primitive i b p g a he (conj_mem_commonKernel hy))

end AbsoluteHodge.Polar
