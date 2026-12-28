module
public import Bridge.EtaleCubical

/-! The constant class under the cubical cohomology comparison. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Cubical
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open TopologicalSpace

theorem equiv_cnst (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (M : Type) [AddCommGroup M] (a : M) :
    ∃ x : (Sing.Betti X M).slice 0, x.val = Sing.bCnst X M a ∧
      equiv X M 0 x = (Betti.coeffUnit (TopSite X) (Cx.single 0 M)).H 0
        ((Cx.single.HEquiv 0 M).symm a) := by
  refine ⟨degreeEquiv (Sing.Co X M) 0
    ((cubicalUnit X M).H 0 ((Cx.single.HEquiv 0 M).symm a)), ?_, ?_⟩
  · rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (Cx.single.cycle _)]
    exact (degreeClass_cl ((Cx.single.cycle (Cx.single.mk 0 a)).map (cubicalUnit X M))).trans
      (Sing.cl_cnst X a)
  · apply (fromConstant_qiso X M 0).injective
    rw [equiv_eq, AddEquiv.symm_apply_apply]
    exact squareH (toMiddle_constants X M) 0 _

end AbsoluteHodge.Bridge.Cubical
