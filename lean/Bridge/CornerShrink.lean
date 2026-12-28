module
public import Bridge.CornerTube
public import Bridge.DyadicNearby

/-! Tautness identifies the two absolute extensions on a single smaller
open neighborhood of the special fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber.Tube
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti
open Disk Disk.Shore
set_option maxHeartbeats 1800000
attribute [local instance] AnRegular.assembled

variable {A : Type} [CommRing A] {F : Fiber A} (T : Tube F) {i : ℤ}

theorem shrink {R : Type} [Ring R] {V : Set (F.total.pt F.s)} (op : IsOpen V)
    (sub : F.special ⊆ V) {x : cohom R T.U i} {y : cohom R V i}
    (h : pullH R (subIncl T.sub) i x = pullH R (subIncl sub) i y) :
    ∃ W : Set (F.total.pt F.s), IsOpen W ∧ F.special ⊆ W ∧
      ∃ (a : W ⊆ T.U) (b : W ⊆ V),
        pullH R (subIncl a) i x = pullH R (subIncl b) i y := by
  let D := T.U ∩ V
  have od : IsOpen D := T.op.inter op
  have e : F.special ⊆ D := subset_inter T.sub sub
  have a : D ⊆ T.U := inter_subset_left
  have b : D ⊆ V := inter_subset_right
  have emb : IsEmbedding (subIncl e) :=
    (IsEmbedding.of_comp_iff (g := Subtype.val) .subtypeVal).mp .subtypeVal
  have eq : pullH R (subIncl e) i (pullH R (subIncl a) i x) =
      pullH R (subIncl e) i (pullH R (subIncl b) i y) := by
    rw [← pullH_comp_apply,← pullH_comp_apply]
    exact h
  obtain ⟨W,ow,sw,hw⟩ := Paired.shrink_eq ((F.total.bettiRegular F.s).isOpen od)
    (F.closed_regular F.bigOpen.isOpen.isClosed_compl) emb eq
  let U := Subtype.val '' W
  have ou : IsOpen U := od.isOpenEmbedding_subtypeVal.isOpenMap _ ow
  have su : F.special ⊆ U := fun z hz =>
    ⟨subIncl e ⟨z,hz⟩,sw (mem_range_self _),rfl⟩
  have d : U ⊆ D := by rintro z ⟨u,_,rfl⟩;exact u.property
  have mem (z : U) : subIncl d z ∈ W := by
    obtain ⟨u,hu,he⟩ := z.property
    exact (show u = subIncl d z from Subtype.ext he) ▸ hu
  let f : C(U,W) := ⟨fun z => ⟨_,mem z⟩,(subIncl d).continuous.subtype_mk _⟩
  refine ⟨U,ou,su,d.trans a,d.trans b,?_⟩
  have g := congrArg (pullH R f i) hw
  simp only [← pullH_comp_apply] at g
  exact g

variable {I : Type} [Fintype I] (x : I → subH ℚ F.bdry i) (c : I → ℂ)
    (N : Nearby.Extension F.special i)

def extension : cohom ℂ N.U i :=
  ∑ j, c j • extendH ℚ ℂ N.U i (N.map (F.central ℚ i (x j)))

theorem shrink_extension {y : subH ℂ T.side i}
    (h : T.read ℂ i y = ∑ j, c j • relExtendH ℚ ℂ (subVal F.bdry) i (x j)) :
    ∃ W : Set (F.total.pt F.s), IsOpen W ∧ F.special ⊆ W ∧
      ∃ (a : W ⊆ T.U) (b : W ⊆ N.U),
        pullH ℂ (subIncl a) i (πH ℂ (subVal T.side) i y) =
        pullH ℂ (subIncl b) i (extension x c N) := by
  apply T.shrink N.op N.sub
  rw [T.read_central ℂ i h]
  simp only [extension,map_sum,map_smul,← extendH_pullH,N.back,F.extend_central]

#print axioms shrink_extension
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber.Tube
