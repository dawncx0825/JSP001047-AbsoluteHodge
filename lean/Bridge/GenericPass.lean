module
public import Bridge.ProjectedTarget
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ConstantFields

/-! Take a smooth open in the joint algebraic locus of the anchor and
the extra coordinates. In particular the new anchor is injective. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds

set_option maxHeartbeats 250000 in
theorem exists_smooth {k : Type} [Field k] [CharZero k] (R : Type) [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] :
    ∃ f : R, f ≠ 0 ∧ Algebra.Smooth k (Localization.Away f) := by
  have : Algebra.IsSmoothAt k (⊥ : Ideal R) := by
    unfold Algebra.IsSmoothAt Localization.AtPrime
    rw [Ideal.primeCompl_bot]
    change Algebra.FormallySmooth k (FractionRing R)
    exact Algebra.FormallySmooth.of_perfectField
  have : Algebra.FinitePresentation k R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,hf,hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal R)
  exact ⟨f,hf,hsm⟩

set_option maxHeartbeats 300000 in
theorem smooth_ring {k : Type} [Field k] [CharZero k] {K : Type} [Field K] [Algebra k K]
    (R : Subalgebra k K) (fg : R.FG) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra k S) (_ : IsDomain S)
      (_ : Algebra.Smooth k S) (j : S →ₐ[k] K), Function.Injective j ∧
      ∀ r ∈ R, r ∈ Set.range j := by
  have : Algebra.FiniteType k R := (R.fg_iff_finiteType).mp fg
  obtain ⟨f,hf,hsm⟩ := exists_smooth (k := k) R
  let S := Localization.Away f
  let a := algebraMap R S
  let b := R.val.toRingHom
  have hb : Function.Injective b := Subtype.val_injective
  have hunit : ∀ y : Submonoid.powers f, IsUnit (b y) := by
    rintro ⟨_,n,rfl⟩
    change IsUnit (b (f ^ n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff b hb).mpr hf)).pow n
  let c : S →+* K := IsLocalization.lift hunit
  have hca : c.comp a = b := RingHom.ext (IsLocalization.lift_eq hunit)
  have hc : Function.Injective c := by
    apply (IsLocalization.lift_injective_iff hunit).mpr
    intro x y
    constructor
    · intro h
      rw [← hca]
      exact congrArg c h
    · exact fun h => congrArg a (hb h)
  let j : S →ₐ[k] K := { c with
    commutes' := by
      intro x
      rw [IsScalarTower.algebraMap_eq k R S]
      exact (DFunLike.congr_fun hca (algebraMap k R x)).trans (R.val.commutes x) }
  refine ⟨S,_,_,hc.isDomain c,hsm,j,hc,?_⟩
  intro r hr
  refine ⟨a ⟨r,hr⟩, ?_⟩
  change c.comp a ⟨r,hr⟩ = r
  rw [hca]
  rfl

variable (V : Hall)

theorem finite_subalgebra {ι : Type} [Finite ι] (x : ι → ℂ) :
    ∃ R : Subalgebra V.E ℂ, R.FG ∧ (∀ r, V.a r ∈ R) ∧ ∀ i, x i ∈ R := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := V.E) (A := V.A)
  let T := V.a '' (s : Set V.A) ∪ Set.range x
  let R := Algebra.adjoin V.E T
  have ht : T.Finite := (s.finite_toSet.image _).union (Set.finite_range _)
  refine ⟨R,⟨ht.toFinset,by rw [Set.Finite.coe_toFinset]⟩,?_,
    fun i => Algebra.subset_adjoin (Set.mem_union_right _ ⟨i,rfl⟩)⟩
  intro r
  have h : r ∈ Algebra.adjoin V.E (s : Set V.A) := by rw [hs];trivial
  induction h using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨_,hy,rfl⟩)
  | algebraMap a => rw [V.a.commutes];exact R.algebraMap_mem _
  | add y z _ _ hy hz => rw [map_add];exact R.add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul];exact R.mul_mem hy hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 680000 in
theorem generic_pass {ι : Type} [Finite ι] (x : ι → ℂ) :
    ∃ (H : Hall) (F : Pass H V), F.Pointed ∧ Function.Injective H.a ∧
      ∀ i, x i ∈ Set.range H.a := by
  obtain ⟨R,fg,ha,hx⟩ := finite_subalgebra V x
  obtain ⟨S,_,_,_,_,j,hj,hr⟩ := smooth_ring R fg
  obtain ⟨L,le,_,fin,sm,geom,he,hc⟩ := Rocks.of_prerequisites.polish j
  let _ : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ V.E)
  let H : Hall := { E := L, A := S, geometric := geom, a := ⟨j.toRingHom,hc⟩ }
  choose f hf using fun r => hr _ (ha r)
  let ψ : V.A →+* S := {
    toFun := f
    map_zero' := hj (by rw [hf,map_zero,map_zero])
    map_one' := hj (by rw [hf,map_one,map_one])
    map_add' := fun r s => hj (by rw [hf,map_add,map_add,hf,hf])
    map_mul' := fun r s => hj (by rw [hf,map_mul,map_mul,hf,hf]) }
  let m : Hom H V := {
    ψ := ψ
    le := le
    comm := fun r => by
      change f (algebraMap V.E V.A r) = algebraMap L S (IntermediateField.inclusion le r)
      rw [← he]
      apply hj
      rw [hf,V.a.commutes,j.commutes] }
  have am : m.Anchored := Sol.ext fun r => hf r
  obtain ⟨F,_,hF⟩ := am.exists_pointed
  exact ⟨H,F,hF,hj,fun i => hr _ (hx i)⟩

end AbsoluteHodge.Bridge.Disk

