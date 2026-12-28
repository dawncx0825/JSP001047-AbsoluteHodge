module
public import Bridge.OpenAxis
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-! Pull a cochain with zero boundary entry through the cubical
augmentation. Only its origin entry survives. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell ZArrow
set_option maxHeartbeats 1800000
variable {ι : Type} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C]
    {X : Cube ι ⥤ C} {P : Cᵒᵖ ⥤ Cx} {n : ℤ}
    {Z : C} {f : Z ⟶ X.obj Cube.empty} [Mono f] (hf : Cube.Factors X f)

theorem pull_origin (y : (Cx.fiber (P.map f.op)).E n) :
    ((Cell.pull P (Cube.toPair X f hf)).f n ((cohPairIso P f).inv.f n y)).val Cube.empty n =
      Cx.fiber.fst y := by
  rw [Cell.val_pull]
  simp [Fintype.sum_sum_type,Cube.toPair_empty_inl,Cube.toPair_empty_inr]
  exact cohPairIso_inv_inr P f y ()

theorem pull_ambient (y : (Cx.fiber (P.map f.op)).E n) (z : Cx.fiber.snd y = 0) :
    Ambient ((Cell.pull P (Cube.toPair X f hf)).f n ((cohPairIso P f).inv.f n y)) := by
  intro a ha q
  have e : ((cohPairIso P f).inv.f n y).val (.inl ()) q = 0 := by
    by_cases h : q = n-1
    · subst q
      exact (cohPairIso_inv_inl P f y ()).trans z
    · exact ((cohPairIso P f).inv.f n y).supp _ _ (by change 0+1+q ≠ n;omega)
  rw [Cell.val_pull]
  have t := Cube.toPair_inr X f hf ⟨a,ha⟩ ()
  simp [Fintype.sum_sum_type,e,t]

#print axioms pull_origin
#print axioms pull_ambient
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
