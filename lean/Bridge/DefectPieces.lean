module
public import Bridge.DefectRegular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-! Restriction to relative dimension strata detects continuity of the defect. -/
@[expose] public noncomputable section
set_option maxHeartbeats 365000
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped Common.Analytic
variable {W : Hall} {Y X : QP W.A} (hY : Y.Proj) (hX : X.Proj)
    (i : X ⟶ Y) (n : ℤ)

def pullFiber (x : W.Mark) : fiber Y n x →ₗ[ℂ] fiber X n x where
  toFun := (i.B (markEval W x) ℂ).slice n
  map_add' := map_add _
  map_smul' c v := Subtype.ext ((i.B_linear (markEval W x) ℂ ℂ).map_smul c v.val)

theorem pull_carry (x y : W.Mark) (v : fiber Y n x) :
    pullFiber i n y (carry hY x y v) = carry hX x y (pullFiber i n x v) :=
  Subtype.ext (hX.woven.universal.motionQ_natural hY.woven.universal ℂ i
    ((PathQ.some x y).push (markEval W).continuous) v.val).symm

theorem pull_measured (x : W.Mark) (p : ℤ) (v : fiber Y n W.zero) :
    pullFiber i n W.zero (measured hY v p x) =
      measured hX (pullFiber i n W.zero v) p x := by
  have hd (v : fiber Y n x) :
      pullFiber i n x (defect hY (markEval W x) n p v) =
        defect hX (markEval W x) n p (pullFiber i n x v) :=
    defect_natural hX hY i (markEval W x) n p v
  unfold measured
  rw [pull_carry hY hX i n x W.zero,hd,pull_carry hY hX i n W.zero x]

theorem pull_joint (v w : fiber Y n W.zero)
    (h : ∀ j : Set.range Y.dimAt,
       pullFiber (Y.pieceι j) n W.zero v = pullFiber (Y.pieceι j) n W.zero w) : v = w := by
  let I := Set.range Y.dimAt
  let s := markEval W W.zero
  have op (j : I) := (Y.pieceι j).hom.isOpenEmbedding_app s
  have cl (j : I) := (Y.pieceι j).hom.isClosedEmbedding_app s
  apply Subtype.ext
  refine Sing.bPull_ext_clopen (fun j => (op j).isEmbedding)
    (fun j => ⟨(cl j).isClosed_range, (op j).isOpen_range⟩) ?_ v.val w.val
    (fun j => congrArg Subtype.val (h j))
  refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ?_
  exact ⟨⟨_, _, Y.dimAt_support z⟩, (Y.piece_app _ z).mpr rfl⟩

end AbsoluteHodge.Bridge.Disk
