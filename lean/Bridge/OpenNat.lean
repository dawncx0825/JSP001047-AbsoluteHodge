module
public import Bridge.OpenCone
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-! Compare two coefficient systems on a pair before pulling back to
the cube, so that the quasi-isomorphism on the cube suffices. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell
set_option maxHeartbeats 600000
attribute [local irreducible] Cx.Hom.H
variable {ι : Type} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C]
    {X : Cube ι ⥤ C} {P Q R : Cᵒᵖ ⥤ Cx.{0}} {n : ℤ}
    {Z : C} {f : Z ⟶ X.obj Cube.empty} [Mono f] (hf : Cube.Factors X f)

theorem compare_pair (τ : Cx.NatX P R) (σ : Cx.NatX Q R)
    (u : ((pair f).coh Q).H n) (y : (Cx.fiber (P.map f.op)).E n)
    (cy : (Cx.fiber (P.map f.op)).Cycle y) (zy : Cx.fiber.snd y = 0)
    (e : (Cx.fiber.map (τ.app _) (τ.app _) (τ.naturality f.op)).H n
        ((Cx.fiber (P.map f.op)).cl y) =
      (Cx.fiber.map (σ.app _) (σ.app _) (σ.naturality f.op)).H n
        ((cohPairIso Q f).hom.H n u)) :
    ∃ a : T X P n, Ambient a ∧ ((Cube.cell X).coh P).Cycle a ∧
      a.val Cube.empty n = Cx.fiber.fst y ∧
      ((Cube.cell X).cohNat τ).H n (((Cube.cell X).coh P).cl a) =
        ((Cube.cell X).cohNat σ).H n ((Cell.pull Q (Cube.toPair X f hf)).H n u) := by
  let v := (cohPairIso P f).inv.f n y
  have cv : ((pair f).coh P).Cycle v := cy.map _
  have eq : ((pair f).cohNat τ).H n (((pair f).coh P).cl v) =
      ((pair f).cohNat σ).H n u := by
    apply (Cx.iso_qiso (cohPairIso R f) n).injective
    rw [Cx.square_H_apply (cohPairIso_nat _ _ τ),Cx.square_H_apply (cohPairIso_nat _ _ σ),
      Cx.Hom.H_cl _ cv]
    unfold v
    rw [Cx.iso_inv_hom_apply]
    exact e
  let F := Cube.toPair X f hf
  refine ⟨(Cell.pull P F).f n v,pull_ambient hf y zy,cv.map _,pull_origin hf y,?_⟩
  have g := congrArg ((Cell.pull R F).H n) eq
  rw [Cx.square_H_apply (cohNat_naturality τ F),Cx.square_H_apply (cohNat_naturality σ F),
    Cx.Hom.H_cl _ cv] at g
  exact g

#print axioms compare_pair
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
