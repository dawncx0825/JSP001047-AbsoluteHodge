module

public import Polar.Projective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-! The clopen loci of constant relative dimension jointly detect Betti classes.
This reduces the twisted geometric orbit problem over a given ring to its
pure-dimensional case, with the original base point and stabilizer. -/

public section
namespace AbsoluteHodge.Polar

open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology Common.Analytic

variable {R : Type} [CommRing R]

private theorem finite_of_geometric (X : QP R) (b : R →+* Qbar) (p : ℕ)
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ))) (h : geometricOrbitFinite X b p v) :
    (Set.range (fun g : fixer b => (weightZero X b p).ρ g.val (emb ℚ_[2] v))).Finite := by
  apply Set.Finite.of_finite_image (f := inflateN (X.pt (arch b)) ℚ_[2] (2*(p:ℤ))) _
    (X.inflateN_bijective ℚ_[2] _ _).injective.injOn
  apply Set.Finite.subset h
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  refine ⟨g, ?_⟩
  simp only [weightZero, twist_ρ, LinearMap.smul_apply, map_smul, X.inflateN_realizeN_ρ]

/-- Joint injectivity of a family of rational linear maps after extension to ℚ₂. -/
private theorem detect_dyadic {I V : Type} {U : I → Type}
    [AddCommGroup V] [Module ℚ V] [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    (f : ∀ i, V →ₗ[ℚ] U i) (h : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    Function.Injective (fun x i => (f i).baseChange ℚ_[2] x) := by
  have zero : (⨅ i, LinearMap.ker (f i)) = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    rw [Submodule.mem_iInf] at hx
    exact h x 0 fun i => (LinearMap.mem_ker.mp
      (hx i)).trans (map_zero _).symm
  have hd := congrArg (fun P : Submodule ℚ V => P.baseChange ℚ_[2]) zero
  simp only [BC.bc_iInf, BC.bc_ker, Submodule.baseChange_bot] at hd
  intro x y e
  rw [← sub_eq_zero, ← Submodule.mem_bot ℚ_[2], ← hd, Submodule.mem_iInf]
  intro i
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact congrFun e i

/-- All dimensions are treated simultaneously. The same element of the
stabilizer acts on each of the finitely many projected classes. -/
theorem pieces_orbit (X : QP R) (b : R →+* Qbar) (p : ℕ) (hp : X.Proj)
    (pureCase : ∀ (Y : QP R) (d : ℕ), Y.Proj → Y.Dim d →
      ∀ v : (Betti (Y.pt (arch b)) ℚ).slice (2*(p:ℤ)),
        emb ℂ v ∈ (Y.realizeN b (2*(p:ℤ))).F p → geometricOrbitFinite Y b p v)
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) : geometricOrbitFinite X b p v := by
  let I := Set.range X.dimAt
  let : Finite I := X.dims_finite
  let Y (i : I) := X.piece i
  let u (i : I) : Y i ⟶ X := X.pieceι i
  let f (i : I) := (bPull ((u i).pt (arch b)).hom.continuous ℚ).sliceQ (2*(p:ℤ))
  have inj := detect_dyadic f (by
    intro x y e
    apply Subtype.ext
    have op (i : I) := (X.pieceι i).hom.isOpenEmbedding_app (arch b)
    have cl (i : I) := (X.pieceι i).hom.isClosedEmbedding_app (arch b)
    refine Sing.bPull_ext_clopen (fun i => (op i).isEmbedding)
      (fun i => ⟨(cl i).isClosed_range, (op i).isOpen_range⟩) ?_ x.val y.val ?_
    · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
      exact ⟨⟨_, _, X.dimAt_support x⟩, (X.piece_app _ x).mpr rfl⟩
    · intro i
      have he := congrArg Subtype.val (e i)
      dsimp only [f] at he
      rw [DG.Hom.coe_sliceQ, DG.Hom.coe_sliceQ] at he
      exact he)
  have fin (i : I) :
      (Set.range (fun g : fixer b =>
        (weightZero (Y i) b p).ρ g.val (emb ℚ_[2] (f i v)))).Finite := by
    apply finite_of_geometric
    apply pureCase (Y i) i (X.piece_proj hp i) (X.piece_dim i)
    rw [← baseChange_emb]
    exact ((u i).hom_seat_slice b _).mh.f _ hv
  apply to_gact X b p v
  apply Set.Finite.of_finite_image _ inj.injOn
  apply (Set.Finite.pi' fin).subset
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ i
  refine ⟨g, ?_⟩
  have h := (((u i).hom_seat_slice b (2*(p:ℤ))).twist p).gal
  have e := (eventually_seat.mp h).2 g g.property (emb ℚ_[2] v)
  rw [baseChange_emb] at e
  exact e.symm

end AbsoluteHodge.Polar
