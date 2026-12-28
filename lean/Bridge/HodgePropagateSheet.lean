module
public import Bridge.HodgePropagateFrame
public import Bridge.CurveChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure

/-! A chosen sheet of a finite étale restriction is open and closed.
Betti restriction is surjective without a nonemptiness assumption. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

open AlgebraicGeometry CategoryTheory Common
variable {A R : Type} [CommRing A] [CommRing R] (b : A →+* R) (hb : b.IsEtCover)
  {X : QP R} (hX : X.Proj)
local notation "hb'" => hb.etale.smooth_ET

theorem cover_proj : (QP.spec b hb').Proj := by
  have := ((RingHom.isEtCover_iff_spMap b).mp hb).1
  change IsProper (Sch.spec b).scheme.hom
  rw [← Sch.PointMap.spec_scheme_spMap]
  infer_instance

include hX in
theorem restrict_proj : (X.restrict b hb').Proj :=
  hX.along (cover_proj b hb) (QP.paramSpec b hb')

include hb in
theorem discrete_sheet (r : A →+* ℂ) : DiscreteTopology ((Sch.spec b).pt r) := by
  let u := Sch.specMap (a := RingHom.id A) b (show b.comp (.id A) = b from rfl)
  have : Etale u.scheme.left := (Sch.etale_specMap_iff rfl).mpr hb.etale
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨e,hx,he⟩ := u.isLocalHomeomorph_app r x
  have eq : e.source = {x} := by
    ext y
    refine ⟨fun hy => e.injOn hy hx ?_,by rintro rfl; exact hx⟩
    rw [← he]
    exact Subtype.ext (show y.val.comp b = x.val.comp b from y.property.trans x.property.symm)
  rw [← eq]
  exact e.open_source

include hX in
theorem sheet_surj (r : R →+* ℂ) :
    Function.Surjective ((X.restrictIncl b hb').B r ℂ) := by
  classical
  let s := r.comp b
  let I := (Sch.spec b).pt s
  have hd : DiscreteTopology I := discrete_sheet b hb s
  have := cover_proj b hb
  have : CompactSpace I := inferInstanceAs (CompactSpace ((QP.spec b hb').space.pt s))
  have : Finite I := finite_of_compact_of_discrete
  let Y := X.restrict b hb'
  let π : Y.pt s → I := (X.projRestrict b hb').hom.app s
  let j (i : I) : X.pt i.val → Y.pt s := fun x => ⟨i,x⟩
  have op (i : I) : IsOpenEmbedding (j i) := by
    have hi : Function.Injective (j i) := fun _ _ e => (Sigma.mk.inj e).2.eq
    have hc : Continuous (j i) := (X.fiberRestrict b hb' i).cont (.id ℂ)
    have hr : Set.range (j i) = π ⁻¹' {i} := by
      ext ⟨u,x⟩
      change _ ↔ u = i
      exact ⟨by rintro ⟨_,e⟩; exact (Sigma.mk.inj e).1.symm, by rintro rfl; exact ⟨_,rfl⟩⟩
    refine ⟨(hc.isClosedEmbedding hi).isEmbedding,?_⟩
    rw [hr]
    exact (isOpen_discrete _).preimage ((X.projRestrict b hb').cont s)
  have partition := PathPartition.of_open op (by
    intro i j ne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨a,rfl⟩ ⟨c,eq⟩
    exact ne (Sigma.mk.inj eq).1.symm) (by
      refine Set.eq_univ_of_forall ?_
      rintro ⟨i,x⟩
      exact Set.mem_iUnion.mpr ⟨i,x,rfl⟩)
  let i : I := ⟨r,rfl⟩
  intro x
  let v : ∀ i : I, (X.B i.val ℂ) := Pi.single i x
  obtain ⟨y,hy⟩ := (partition.b_bijective_finite (M:=ℂ)).surjective v
  exact ⟨y,(congrFun hy i).trans (Pi.single_eq_same _ _)⟩

end AbsoluteHodge.Bridge.Disk
