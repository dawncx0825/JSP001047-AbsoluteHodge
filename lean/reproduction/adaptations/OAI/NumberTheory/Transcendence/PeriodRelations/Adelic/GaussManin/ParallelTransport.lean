module

import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Evaluation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Connection
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.HorizontalLifts
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods

/-!
# Horizontal analytic sections realize sections in the Betti local system

Here, existence of such a section means a class on the total space
over the disk, with the right evaluations in every fiber.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace LogFam

open ZArrow in
lemma induce {C : Type*} [Category* C] (X : Cell C) :
    ∃ W : Cell (InducedCategory C X.X), W.map (inducedFunctor X.X) = X := by
  let F := inducedFunctor X.X
  let W := X.lift F (fun i => i) (fun _ => Iso.refl _)
    (fun _ _ => mapZ_surjective F _)
  refine ⟨W, (Cell.mk.injEq ..).mpr ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    heq_of_eq (funext fun i => funext fun j => ?_)⟩⟩
  change mapZ F (W.d i j) = _
  rw [Cell.mapZ_lift_d]
  change ZArrow.comp (FreeAbelianGroup.of (𝟙 _))
    (ZArrow.comp (X.d i j) (FreeAbelianGroup.of (𝟙 _))) = _
  simp

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin
