module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import PeriodBridge.Cut
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Integrators

/-!
# Mixed Hodge theory assembly

Use integrators of two kinds:

* The one computing our cohomology (extend; cell).
* The error of extension descent at a good pair. Since unfiltered descent
  holds and we have strictness for this integrator too, we also have
  descent for the filtrations!
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite Function AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Deligne Analytic

variable {K : Type} [Field K]

namespace Deligne

variable {A B : (SNC K)ᵒᵖ ⥤ Cx}

lemma descent_of_strict (a : Cx.NatX A B)
    (h : ∀ Y n, Injective ((Integrator.error Y).hmap a n))
    (hB : (unit B).Qiso) :
    (unit A).Qiso := by
  intro Y
  refine (Integrator.error_acyclic Y.unop).mp fun n => ⟨fun _ _ => h Y.unop n ?_⟩
  exact ((Integrator.error_acyclic Y.unop).mpr (hB Y) n).elim ..

lemma descent_of_qiso {a : Cx.NatX A B} (ha : a.Qiso) (hA : (unit A).Qiso) :
    (unit B).Qiso := by
  intro Y
  apply (ha Y).cancel_right
  rw [← Cx.NatX.comp_app, ← unit_naturality]
  exact (extendMap_qiso ha _).comp (hA Y)

end Deligne

namespace Geo

open DiffSpace
attribute [local irreducible]
  derived sections into
  derivedF DiffSpace.sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget
  toHol
  CxSh.god CxSh.sectionCx CxSh.Hom.rg CxSh.Arrow.rg
  snTest
  Deligne.extend extendMap fullUnit unit
  Cell.coh Cell.cohNat

attribute [local semireducible] holExt holFil holUnit holFilUnit holFilInc
attribute [local implicit_reducible] holExt holFil SnPair.openF

variable (s : K →+* ℂ)

namespace CutAssembly

lemma inj [AnalyticFiltered] [LogPurity] (I : Integrator (SNC K)ᵒᵖ) (p n) :
    Injective (I.hmap ((LogHolOpen s).comp (LogHolinc s p)) n) := by
  rw [I.hmap_comp]
  exact (I.qiso (qiso_LogHolOpen s) n).1.comp (PeriodCut.inj_F s I p n)

end CutAssembly

theorem HodgeComparison.cutStep [AnalyticFiltered] [LogPurity] :
    HodgeComparison where
  inj X s n p := CutAssembly.inj s (Integrator.cell X).extended p n
  unitF s p := by
    refine descent_of_strict _ (fun Y => CutAssembly.inj s (Integrator.error Y) p) ?_
    rw [← restrict_fullUnit]
    exact fun Y => qiso_holUnit s Y.unop.U

end Geo
end OAI.NumberTheory.Transcendence
