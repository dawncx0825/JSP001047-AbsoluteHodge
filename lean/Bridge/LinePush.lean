module
public import Bridge.HodgePropagateSheet
public import Bridge.CurveInvariantLattice

/-! Extend a marked rational Hodge class by zero from one sheet to the
entire finite étale family. The two complementary cuts detect membership
after restriction to all sheets. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

open Common
variable {A R : Type} [CommRing A] [CommRing R] (b : A →+* R) (hb : b.IsEtCover)
  {X : QP R} (hX : X.Proj)
local notation "hb'" => hb.etale.smooth_ET

include hX in
theorem sheet_bijective (s : A →+* ℂ) (M : Type) [AddCommGroup M] :
    Function.Bijective (fun v : (X.restrict b hb').B s M =>
      fun i : (Sch.spec b).pt s => (X.fiberRestrict b hb' i).B (.id ℂ) M v) := by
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
  exact partition.b_bijective_finite (M:=M)

include hX in
theorem sheet_detects (s : A →+* ℂ) (n p : ℤ)
    (v : ((X.restrict b hb').B s ℂ).slice n)
    (hv : ∀ i : (Sch.spec b).pt s,
      (X.fiberRestrict b hb' i).B (.id ℂ) ℂ v.val ∈ (X.MH i.val).F p) :
    v.val ∈ ((X.restrict b hb').MH s).F p := by
  let Y := X.restrict b hb'
  have hc := opposed Y s n p (restrict_proj b hb hX)
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp
    (eq_top_iff.mp hc.sup_eq_top (Submodule.mem_top (x := v)))
  have zero : z = 0 := by
    apply Subtype.ext
    apply (sheet_bijective b hb hX s ℂ).injective
    funext i
    let u := X.fiberRestrict b hb' i
    have h := QP.MH_pull u (.id ℂ)
    have hf : (u.B (.id ℂ) ℂ).slice n y ∈ cutF X i.val n p := h.f p hy
    have hg : (u.B (.id ℂ) ℂ).slice n z ∈ cutG X i.val n (n+1-p) := h.g _ hz
    have he : (u.B (.id ℂ) ℂ).slice n z ∈ cutF X i.val n p := by
      rw [eq_sub_of_add_eq' e,map_sub]
      exact (cutF X i.val n p).sub_mem (hv i) hf
    have hz' := Submodule.disjoint_def.mp (opposed X i.val n p hX).disjoint _ he hg
    exact (congrArg Subtype.val hz').trans (map_zero (u.B (.id ℂ) ℂ)).symm
  rw [zero,add_zero] at e
  exact e ▸ hy


include hX in
theorem sheet_push_slice (r : R →+* ℂ) (n p : ℤ)
    (w : (X.B r ℚ).slice n) (hw : complexBetti w.val ∈ (X.MH r).F p) :
    ∃ v : ((X.restrict b hb').B (r.comp b) ℚ).slice n,
      complexBetti v.val ∈ ((X.restrict b hb').MH (r.comp b)).F p ∧
      (X.restrictIncl b hb').B r ℚ v.val = w.val ∧
      ∀ i : (Sch.spec b).pt (r.comp b), i ≠ ⟨r,rfl⟩ →
        (X.fiberRestrict b hb' i).B (.id ℂ) ℚ v.val = 0 := by
  classical
  let s := r.comp b
  let I := (Sch.spec b).pt s
  let j : I := ⟨r,rfl⟩
  let Y := X.restrict b hb'
  let u : ∀ i : I, X.B i.val ℚ := Pi.single j w.val
  obtain ⟨v,hv⟩ := (sheet_bijective b hb hX s ℚ).surjective u
  let y := (Y.B s ℚ).sliceProj n v
  have eq (i : I) : (X.fiberRestrict b hb' i).B (.id ℂ) ℚ y.val =
      (X.B i.val ℚ).part n (u i) := by
    rw [← congrFun hv i]
    exact ((X.fiberRestrict b hb' i).B (.id ℂ) ℚ).part_apply₀ n v |>.symm
  have hit : (X.fiberRestrict b hb' j).B (.id ℂ) ℚ y.val = w.val := by
    rw [eq]
    have eu : u j = w.val := by simp [u]
    exact (congrArg ((X.B j.val ℚ).part n) eu).trans
      (DG.mem_slice.mp w.property).eq
  have zero (i : I) (hi : i ≠ j) : (X.fiberRestrict b hb' i).B (.id ℂ) ℚ y.val = 0 := by
    rw [eq,show u i = 0 from Pi.single_eq_of_ne hi _,map_zero]
  refine ⟨y,?_,hit,zero⟩
  apply sheet_detects b hb hX s n p ((bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice n y)
  intro i
  have he : (X.fiberRestrict b hb' i).B (.id ℂ) ℂ (complexBetti y.val) =
      complexBetti ((X.fiberRestrict b hb' i).B (.id ℂ) ℚ y.val) :=
    bPull_bCoeff ((X.fiberRestrict b hb' i).cont (.id ℂ)) _ y.val
  change (X.fiberRestrict b hb' i).B (.id ℂ) ℂ (complexBetti y.val) ∈ _
  rw [he]
  by_cases hij : i = j
  · subst i
    rw [hit]
    exact hw
  · rw [zero i hij,complexBetti,map_zero]
    exact ((X.MH i.val).F p).zero_mem

include hX in
theorem sheet_push (r : R →+* ℂ) (p : ℕ)
    (w : (X.B r ℚ).slice (2*(p:ℤ))) (hw : complexBetti w.val ∈ (X.MH r).F p) :
    ∃ v : ((X.restrict b hb').B (r.comp b) ℚ).slice (2*(p:ℤ)),
      complexBetti v.val ∈ ((X.restrict b hb').MH (r.comp b)).F p ∧
      (X.restrictIncl b hb').B r ℚ v.val = w.val := by
  obtain ⟨v,hv,h,_⟩ := sheet_push_slice b hb hX r _ p w hw
  exact ⟨v,hv,h⟩

end AbsoluteHodge.Bridge.Disk
