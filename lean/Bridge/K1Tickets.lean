module
public import Bridge.K1Price
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExtensionSelection

/-! Uniform prefix selection from arithmetic tickets. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Filter Topology
open Schanuel ShiftedLattice VolumeComparison PriceSelection
open scoped OAI.Analysis.Harmonic

variable [FieldComparison.CentroidCosts] {I : Type} {U : Ultrafilter ℕ}

lemma permit_transfer {L : Leaf I} {P Q : PacketChoices L U → Prop} {r : ℝ}
    (h : Permit r P) (imp : ∀ c, P c → Q c) : Permit r Q := by
  obtain ⟨s,h⟩ := h
  refine ⟨s,fun d hd v free => ?_⟩
  obtain ⟨t,p,h⟩ := h d hd v free
  exact ⟨t,p,fun book pick pass => imp _ (h book pick pass)⟩

variable [Digit] {ι : Type} {V : Chapel}
    (a : ι → Hour V I) (free : U.toFilter ≤ atTop)

def tickets [JointSelection] [RationalTests.Stock] [Finite I] (free : U.toFilter ≤ atTop) :
    Purchase (fun i => PacketChoices (a i).leaf U) where
  can _ := Permit
  weaken h le := Permit.weaken h le
  mono h imp := permit_transfer h imp
  combine h := Permit.all h
  limit := printLimit I (1/2)
  pos := printLimit_pos _ (by norm_num)
  redeem h le := Permit.redeem h free le
  start _ := Permit.councils free

end AbsoluteHodge.Bridge.K1
