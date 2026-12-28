module
public import Bridge.DescendNF
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Transcendence.Fields.Core
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! A model of an arbitrary smooth projective complex scheme over
an algebraically closed subfield of finite transcendence degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ComplexCase
open AlgebraicGeometry CategoryTheory Cardinal IntermediateField
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Common Plate
open OAI.NumberTheory.Transcendence
set_option maxHeartbeats 1100000

theorem subfield (R : Subalgebra ℚ ℂ) (fg : R.FG) :
    ∃ k : IntermediateField ℚ ℂ, IsAlgClosed k ∧ Algebra.trdeg ℚ k < ℵ₀ ∧
      ∃ t : R →+* k, k.val.toRingHom.comp t = R.val.toRingHom := by
  obtain ⟨s,hs⟩ := fg
  let a : s → ℂ := Subtype.val
  let F := IntermediateField.adjoin ℚ (Set.range a)
  let k := F.acl
  have ht : Algebra.trdeg ℚ k < ℵ₀ := by
    unfold k
    rw [← bot_relDegree,relDegree_acl,bot_relDegree]
    exact (trdeg_adjoin_le ℚ a).trans_lt (mk_lt_aleph0_iff.mpr inferInstance)
  have h : R ≤ k.toSubalgebra := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro z hz
    exact F.le_acl (IntermediateField.subset_adjoin ℚ _ (Set.mem_range.mpr ⟨⟨z,hz⟩,rfl⟩))
  exact ⟨k,inferInstanceAs (IsAlgClosed F.acl),ht,(Subalgebra.inclusion h).toRingHom,rfl⟩

theorem model (Y : SchFT ℂ) (hs : Smooth Y.π) (hp : IsProjective Y.π) :
    ∃ (k : IntermediateField ℚ ℂ), IsAlgClosed k ∧ Algebra.trdeg ℚ k < ℵ₀ ∧
    ∃ X : SchFT k, Smooth X.π ∧ IsProjective X.π ∧
    ∃ f : Cell.Along (Cell.single Y) (Cell.single X) (Sp.map k.val.toRingHom), f.IsCart := by
  obtain ⟨i,V,hV,⟨e⟩⟩ := (Plate.Spread.proj (RingNet.finStageNet ℚ ℂ)
    (asQP Y hs hp) (asQP_proj Y hs hp)).exists
  obtain ⟨k,ck,tk,t,eq⟩ := subfield i.subalg i.fg
  obtain ⟨g,hg⟩ := spread_pullback Y hs hp V i.subalg.val.toRingHom e
  let u := Sp.map k.val.toRingHom
  let r := Sp.map t
  let X := (asSFT V).baseChange r
  let q := ((asSFT V).cart r).pb
  have w : u ≫ r = Sp.map i.subalg.val.toRingHom := by
    rw [← Sp.map_comp,eq]
  have l : g ≫ (asSFT V).π = (Y.π ≫ u) ≫ r := by rw [Category.assoc,w];exact hg.w
  let d := q.lift _ _ l
  have ld : d ≫ X.π = Y.π ≫ u := q.lift_snd ..
  have pc : IsPullback d Y.π X.π u := by
    refine IsPullback.of_right ?_ ld q
    rw [show d ≫ _ = g from q.lift_fst _ _ l,w]
    exact hg
  refine ⟨k,ck,tk,X,?_,?_,Cell.Along.single _ d ld,Cell.Along.isCart_single _ d ld pc⟩
  · exact MorphismProperty.of_isPullback (P := @Smooth) q V.smooth
  · exact MorphismProperty.of_isPullback (P := @IsProjective) q (asSFT_projective V hV)

#print axioms model
end AbsoluteHodge.Bridge.ComplexCase
