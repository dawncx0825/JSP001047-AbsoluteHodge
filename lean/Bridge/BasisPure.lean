module
public import Bridge.OrbitRealEffective
public import Bridge.WeightedGrading

/-! The weight of the effective panel includes the final twist. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec PeriodBounds.MarkedSystems
open PeriodBounds.FlagInterpolation OrbitFrame

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def SingleWeight (M : MHS I) (a : ℤ) : Prop :=
  ∀ i, M.W i = if a ≤ i then ⊤ else ⊥

variable {M : MHS I} {N : MHS J} {a : ℤ}

theorem SingleWeight.adapted (h : SingleWeight M a) :
    AdaptedWeight M (fun _ => a) := by
  intro i
  ext x
  rw [h,mem_std]
  by_cases e : a ≤ -i
  · simp [e,show ¬ -a < i by omega]
  · simp [e,show -a < i by omega,funext_iff]

theorem SingleWeight.dual (h : SingleWeight M a) : SingleWeight M.dual (-a) := by
  intro i
  change dotPerp (M.W (-1-i)) = _
  rw [h]
  by_cases e : -a ≤ i
  · simp [e,show ¬ a ≤ -1-i by omega,dotPerp_bot]
  · simp [e,show a ≤ -1-i by omega,dotPerp_top]

theorem SingleWeight.sum (h : SingleWeight M a) (g : SingleWeight N a) :
    SingleWeight (M.sum N) a := by
  intro i
  change sumSub (M.W i) (N.W i) = _
  rw [h,g]
  split
  · exact top_unique fun _ _ => ⟨trivial,trivial⟩
  · apply bot_unique
    intro x hx
    obtain ⟨l,r⟩ := mem_sumSub.mp hx
    change x ∘ Sum.inl = 0 at l
    change x ∘ Sum.inr = 0 at r
    exact show x = 0 from funext fun j => Sum.rec (fun t => congrFun l t) (fun t => congrFun r t) j

theorem SingleWeight.renumber (h : SingleWeight M a) (e : I ≃ J) :
    SingleWeight (renumberHodge M e) a := by
  intro i
  change (M.W i).comap _ = _
  rw [h]
  split
  · exact top_unique fun _ _ => trivial
  · apply bot_unique
    intro x hx
    rw [Submodule.mem_comap,mulVecLin_apply,basisMap_mulVec_equiv,Equiv.symm_symm,Submodule.mem_bot] at hx
    exact show x = 0 from funext fun j => by simpa using congrFun hx (e.symm j)

end AbsoluteHodge.Bridge.Disk
