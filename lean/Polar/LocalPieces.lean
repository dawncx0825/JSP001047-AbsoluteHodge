module

public import Polar.GeoOrbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-! The clopen loci of constant relative dimension jointly detect Betti classes.
The finite intersection of the resulting identity neighborhoods fixes the
original class after the Tate twist. -/

public section
namespace AbsoluteHodge.Polar

open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology Common.Analytic

variable {R : Type} [CommRing R]

/-- Joint injectivity of a family of rational linear maps after extension to ℂ. -/
private theorem detect_complex {I V : Type} {U : I → Type}
    [AddCommGroup V] [Module ℚ V] [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    (f : ∀ i, V →ₗ[ℚ] U i) (h : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    Function.Injective (fun x i => (f i).baseChange ℂ x) := by
  have zero : (⨅ i, LinearMap.ker (f i)) = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    rw [Submodule.mem_iInf] at hx
    exact h x 0 fun i => (LinearMap.mem_ker.mp
      (hx i)).trans (map_zero _).symm
  have hd := congrArg (fun P : Submodule ℚ V => P.baseChange ℂ) zero
  simp only [BC.bc_iInf, BC.bc_ker, Submodule.baseChange_bot] at hd
  intro x y e
  rw [← sub_eq_zero, ← Submodule.mem_bot ℂ, ← hd, Submodule.mem_iInf]
  intro i
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact congrFun e i

/-- The class is locally fixed once each pure-dimensional pullback is. -/
theorem pieces_local (X : QP R) (b : R →+* Qbar) (p : ℕ) (hp : X.Proj)
    (pureCase : ∀ (Y : QP R) (d : ℕ), Y.Proj → Y.Dim d →
      ∀ v : (Betti (Y.pt (arch b)) ℚ).slice (2*(p:ℤ)),
        emb ℂ v ∈ (Y.realizeN b (2*(p:ℤ))).F p →
          ∀ᶠ g in 𝓝 1, (weightZero Y b p).rhoC g (emb ℂ v) = emb ℂ v)
    (v : (Betti (X.pt (arch b)) ℚ).slice (2*(p:ℤ)))
    (hv : emb ℂ v ∈ (X.realizeN b (2*(p:ℤ))).F p) :
    ∀ᶠ g in 𝓝 1, (weightZero X b p).rhoC g (emb ℂ v) = emb ℂ v := by
  let I := Set.range X.dimAt
  let : Finite I := X.dims_finite
  let Y (i : I) := X.piece i
  let u (i : I) : Y i ⟶ X := X.pieceι i
  let f (i : I) := (bPull ((u i).pt (arch b)).hom.continuous ℚ).sliceQ (2*(p:ℤ))
  have inj := detect_complex f (by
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
  have fixed : ∀ᶠ g in 𝓝 1, ∀ i : I,
      (f i).baseChange ℂ ((weightZero X b p).rhoC g (emb ℂ v)) =
      (f i).baseChange ℂ (emb ℂ v) := by
    rw [eventually_all]
    intro i
    have h := (u i).hom_seat_slice b (2*(p:ℤ))
    have hv' : emb ℂ (f i v) ∈ ((Y i).realizeN b (2*(p:ℤ))).F p := by
      rw [← baseChange_emb]
      exact h.mh.f _ hv
    have he := pureCase (Y i) i (X.piece_proj hp i) (X.piece_dim i) (f i v) hv'
    filter_upwards [((h.twist p).galC).filter_mono (nhds_le_seat b), he] with g hg hg'
    exact (hg (emb ℂ v)).trans (by rw [baseChange_emb]; exact hg')
  exact fixed.mono fun _ hg => inj (funext hg)

end AbsoluteHodge.Polar
