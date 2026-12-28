module
public import Bridge.OrbitRealShoreDual

/-! An isomorphism of mixed Hodge structures in repeated coordinates determines the target even when the rank-one factor has arithmetic monodromy. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Unique J]

    {V : HodgeSystem p C.W I} {A : HodgeSystem p H I} {R : HodgeSystem p H J}

open Groups MumfordTate.Spec IteratedPeriods
open scoped Kronecker

theorem repeat_comm (M : Matrix I I ℂ) :
    repeatMatrix I J * M = (M ⊗ₖ (1 : Matrix J J ℂ)) * repeatMatrix I J := by
  ext ⟨i,j⟩ k
  have hj : j = default := Subsingleton.elim ..
  simp [repeatMatrix, Matrix.mul_apply, Fintype.sum_prod_type,hj]

theorem repeat_eq {M : MHS I} {N : MHS J} {P : MHS (I × J)}
    (e : N.W 0 = ⊤ ∧ N.F 0 = ⊤) (f : M.IsHom P (repeatMatrix I J)) : M.tens N = P := by
  have hr : (repeatComplex I J).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (repeatComplex I J).surjective
  have a : (M.tens N).IsHom P 1 := by
    refine ⟨(M.tens N).sys.isHom_id.rat,fun j => ?_,fun j => ?_⟩
    · have w := f.strictW j
      rw [repeat_lin,hr,top_inf_eq,← (repeat_filtrations M e j).1] at w
      simpa using w.le
    · have w := f.strictF j
      rw [repeat_lin,hr,top_inf_eq,← (repeat_filtrations M e j).2] at w
      simpa using w.le
  refine MHS.action_injective (MonoidHom.ext fun t => Units.ext ?_)
  simpa using a.comm t

end AbsoluteHodge.Bridge.Disk.Shore
