module
public import Bridge.HodgePrePure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-! Arbitrary projective objects, including those with components of different
dimensions. Restriction to all the clopen pieces is an isomorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.FixedRows
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology Common.Analytic
open AbsoluteHodge.Polar

theorem tests_of_pi {I : Type} [Finite I] {V : Type} [AddCommGroup V] [Module ℚ V]
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)]
    {X : Rzn V} (Y : ∀ i, Rzn (W i)) (f : ∀ i, V →ₗ[ℚ] W i)
    (hf : ∀ i, X.Hom (Y i) (f i))
    (h : Function.Bijective (LinearMap.pi f)) (hy : ∀ i, Tests (Y i)) : Tests X := by
  classical
  let := Fintype.ofFinite I
  let e := LinearEquiv.ofBijective (LinearMap.pi f) h
  have he : X.Hom (Rzn.pi Y) e.toLinearMap := Rzn.Hom.pi hf
  constructor
  · intro v hv h0
    apply e.injective
    rw [map_zero]
    exact funext fun i => (hy i).vec (f i v) (hv.map (hf i).gal)
      fun a ha => h0 (a ∘ₗ f i) (ha.pull (hf i).gal)
  · intro a ha h0
    have ds : (a ∘ₗ e.symm.toLinearMap) = 0 := by
      apply (LinearMap.lsum ℚ W ℚ).symm.injective
      rw [map_zero]
      funext i
      let j := e.symm.toLinearMap ∘ₗ LinearMap.single ℚ W i
      have hj : (Y i).Hom X j := he.symm.comp (Rzn.hom_single Y i)
      exact (hy i).cov (a ∘ₗ j) (ha.pull hj.gal) fun u hu => h0 _ (hu.map hj.gal)
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := e.symm.surjective v
    exact DFunLike.congr_fun ds w

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p : ℕ) (hp : X.Proj)

include hp in
theorem tests_projective : Tests (weightZero X b p) := by
  let I := Set.range X.dimAt
  let : Finite I := X.dims_finite
  let Y (i : I) := X.piece i
  let u (i : I) : Y i ⟶ X := X.pieceι i
  let f (i : I) := (bPull ((u i).pt (arch b)).hom.continuous ℚ).sliceQ (2*(p:ℤ))
  refine tests_of_pi (fun i => weightZero (Y i) b p) f
    (fun i => (((u i).hom_seat_slice b (2*(p:ℤ))).twist p).mono (nhds_le_seat b))
    ?_ (fun i => tests_dim (Y i) b p i (X.piece_proj hp i) (X.piece_dim i))
  have op (i : I) := (X.pieceι i).hom.isOpenEmbedding_app (arch b)
  have part := PathPartition.of_open op (by
    intro i j ne
    refine Set.disjoint_left.mpr fun x hi hj => ne (Subtype.ext ?_)
    exact ((X.piece_app _ x).mp hi).symm.trans ((X.piece_app _ x).mp hj)) (by
      refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
      exact ⟨⟨_, _, X.dimAt_support x⟩, (X.piece_app _ x).mpr rfl⟩)
  have bij := part.b_bijective_finite (M := ℚ)
  constructor
  · intro v w h
    exact Subtype.ext (bij.injective (funext (fun i => congrArg Subtype.val (congrFun h i))))
  · intro v
    obtain ⟨w,hw⟩ := bij.surjective (fun i => (v i).val)
    refine ⟨(Betti (X.pt (arch b)) ℚ).sliceProj (2*(p:ℤ)) w,funext fun i => Subtype.ext ?_⟩
    have e := congrFun hw i
    change bPull (part.continuous i) ℚ ((Betti (X.pt (arch b)) ℚ).part (2*(p:ℤ)) w) = (v i).val
    exact ((bPull (part.continuous i) ℚ).part_apply₀ (2*(p:ℤ)) w).symm.trans
      ((congrArg ((Betti ((Y i).pt (arch b)) ℚ).part (2*(p:ℤ))) e).trans
        (DG.mem_slice.mp (v i).property).eq)

end AbsoluteHodge.Bridge.FixedRows
