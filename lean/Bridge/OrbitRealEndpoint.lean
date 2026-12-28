module
public import Bridge.OrbitRealCharacter

/-! The target of the restriction map need only be given at the
auxiliary section. Pull it back along the projection of the line. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {W : Hall} (C : Cage W)

def down : Pass C.W W := C.baseHom_anchored.exists_pointed.choose

theorem down_gate : (down C).comp C.gate = Pass.id W := by
  have h : ((down C).comp C.gate).toHom = Hom.id W := by
    rw [Pass.comp_toHom,Cage.gate_toHom]
    exact (congrArg (fun u : Hom C.W W => u.comp C.originHom)
      C.baseHom_anchored.exists_pointed.choose_spec.1).trans C.retract
  refine Pass.ext (congrArg Hom.ψ h) (DFunLike.coe_injective (W.covering.eq_of_comp_eq
    ((down C).comp C.gate).lift.continuous (Pass.id W).lift.continuous
    (funext fun x => ?_) W.zero ?_))
  · exact (((down C).comp C.gate).loc_lift x).trans
      (congrArg (fun u => Hom.pt u (W.loc x)) h)
  · exact Pass.Pointed.comp C.baseHom_anchored.exists_pointed.choose_spec.2 C.gate_zero

variable {C} {p : ℕ} [Fact p.Prime]
    {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] [Unique J]
    {V : HodgeSystem p C.W I} {U : HodgeSystem p W J}

theorem generates_endpoint (h : V.IntegralVariation 0) (hi : IrredAtHome C V.toArithmeticSystem)
    (f : (V.pull C.gate).Map U) (hf : f.β ≠ 0) :
    C.Generates (V.dual.tensor (U.pull (down C))) := by
  have eq : (U.pull (down C)).pull C.gate = U := by
    rw [← HodgeSystem.pull_comp,down_gate,HodgeSystem.pull_id]
  suffices ∃ a : (V.pull C.gate).Map ((U.pull (down C)).pull C.gate), a.β ≠ 0 by
    obtain ⟨a,ha⟩ := this
    exact generates_map h hi a ha
  rw [eq]
  exact ⟨f,hf⟩

end AbsoluteHodge.Bridge.Disk
