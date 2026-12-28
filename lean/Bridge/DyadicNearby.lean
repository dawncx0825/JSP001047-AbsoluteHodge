module
public import Bridge.DyadicPencil
public import Bridge.SharpBetti
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps

/-! Proper base change on the Betti side for an arbitrary chart. Use
tautness on the chart, so the curve of parameters need not be injective,
and the central fiber is allowed to be singular. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Paired
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti
set_option maxHeartbeats 1900000

variable {R X D : Type} [Ring R] [TopologicalSpace X] [TopologicalSpace D] {i : ℤ}

theorem shrink_eq {a : C(D,X)} (hx : BettiRegular X) (hd : BettiRegular D)
    (ha : IsEmbedding a) {x y : cohom R X i} (h : pullH R a i x = pullH R a i y) :
    ∃ W : Set X, IsOpen W ∧ range a ⊆ W ∧ pullH R (subVal W) i x = pullH R (subVal W) i y := by
  let := Tautness.assemblyStep
  have h' : pullH R a i (x-y) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨v,hv⟩ := (exact_πH_pullH R a i _).mp h'
  obtain ⟨W,ho,t,z,rfl⟩ := lift_fromSub a hx hd ha v
  refine ⟨W,ho,t,sub_eq_zero.mp ?_⟩
  rw [← map_sub,← hv,πH_fromSub,pullH_πH]

variable {S T : Scheme.{0}} (u : S ⟶ T) [IsSFT u] (Y : SFT S) {t : T.pt ℂ}
attribute [local instance] AnRegular.assembled ZigComparison.assembled

def fiberIncl (y : u.An t) : C(Y.pt y.val,(Y.post u).pt t) :=
  ⟨fun x => ⟨x.val,(Scheme.pt.pt_comp _ _ _).trans ((congrArg u.pt x.property).trans y.property)⟩,
    continuous_subtype_val.subtype_mk _⟩

def localIncl (y : u.An t) {U : Set ((Y.post u).pt t)} (h : ∀ x, fiberIncl u Y y x ∈ U) :
    C(Y.pt y.val,U) := ⟨fun x => ⟨_,h x⟩,(fiberIncl u Y y).continuous.subtype_mk _⟩

theorem read_chart (y : u.An t) (b : Et.cohom R Y.X i) :
    pullH R (fiberIncl u Y y) i (Arch.EB (Y.post u).π t R i b) =
      Arch.EB Y.π y.val R i b := by
  have e := Arch.EB_square Y (Y.post u) (𝟙 Y.X) (fiberIncl u Y y)
    (fun x => by rw [Scheme.pt.pt_id]; rfl) b
  simp only [Et.pull_id,Cx.Hom.id_H,AddMonoidHom.id_apply] at e
  exact e.symm

theorem compare_chart [IsProper Y.π] (y : u.An t)
    {U : Set ((Y.post u).pt t)} (ho : IsOpen U) (h : ∀ x, fiberIncl u Y y x ∈ U)
    (b : Et.cohom R Y.X i) (v : cohom R U i)
    (e : pullH R (localIncl u Y y h) i v = Arch.EB Y.π y.val R i b) :
    ∀ᶠ z in 𝓝 y, ∃ k : ∀ x, fiberIncl u Y z x ∈ U,
      pullH R (localIncl u Y z k) i v = Arch.EB Y.π z.val R i b := by
  let c := pullH R (subVal U) i (Arch.EB (Y.post u).π t R i b)
  have eq : pullH R (localIncl u Y y h) i v = pullH R (localIncl u Y y h) i c := by
    unfold c
    rw [← pullH_comp_apply]
    exact e.trans (read_chart u Y y b).symm
  have emb : IsEmbedding (localIncl u Y y h) := by
    have h₁ : IsEmbedding (fun a : U => a.val.val) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact (IsEmbedding.of_comp_iff h₁).mp IsEmbedding.subtypeVal
  obtain ⟨V,op,g,hv⟩ := shrink_eq (((Y.post u).bettiRegular t).of_isOpenEmbedding
    ho.isOpenEmbedding_subtypeVal) (Y.bettiRegular y.val) emb eq
  let f : (Y.post u).pt t → u.An t := Y.π.an (π := (Y.post u).π) (π' := u) rfl
  have closed : IsClosedMap f := (Y.π.isProperMap_an rfl).isClosedMap
  have near := closed.eventually_nhds_fiber y (p := fun x => x ∈ Subtype.val '' V) (by
    intro x hx
    apply (ho.isOpenEmbedding_subtypeVal.isOpenMap _ op).eventually_mem
    have ex : Y.π.pt x.val = y.val := congrArg Subtype.val hx
    let d : Y.pt y.val := ⟨x.val,ex⟩
    exact ⟨localIncl u Y y h d,g (mem_range_self d),rfl⟩)
  filter_upwards [near] with z hz
  have inc (x : Y.pt z.val) : fiberIncl u Y z x ∈ Subtype.val '' V :=
    hz _ (Subtype.ext x.property)
  let j : C(Y.pt z.val,V) :=
    ⟨fun x => ⟨(inc x).choose,(inc x).choose_spec.1⟩,by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      apply IsInducing.subtypeVal.continuous_iff.mpr
      exact (fiberIncl u Y z).continuous.congr fun x => (inc x).choose_spec.2.symm⟩
  have k : ∀ x, fiberIncl u Y z x ∈ U := fun x => (inc x).choose_spec.2 ▸ (inc x).choose.property
  have ej : (subVal V).comp j = localIncl u Y z k :=
    ContinuousMap.ext fun x => Subtype.ext (inc x).choose_spec.2
  have hh := congrArg (pullH R j i) hv
  rw [← pullH_comp_apply,← pullH_comp_apply,ej] at hh
  refine ⟨k,hh.trans ?_⟩
  unfold c
  rw [← pullH_comp_apply]
  exact read_chart u Y z b

#print axioms compare_chart
end AbsoluteHodge.Bridge.Disk.Shore.Paired
