module
public import OAI.NumberTheory.Transcendence.Geo.Log.LogHol

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FilComparison
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexDiagram
import OAI.NumberTheory.Transcendence.Geo.TopSite.Compute
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-! Relative filtered comparison via global sections of the sheaf of smooth
forms in Fᵖ.  Work on the diagram itself, so that the primitive on the
boundary inherits the filtration as well as the closed form upstairs. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 2800000
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg

variable (p : ℤ)
def filteredDiagram : (smoothCoeffs .hol).Subcomplex where
  obj X := Form.shFil X p
  mapsTo f := Form.mapsTo_shFil f.toContinuousMap f.regAt

def filteredArrow :
    (holCoeffs.cut p).cx.Hom (filteredDiagram p).cx :=
  holToSmooth.cxHom.restrict (A := holCoeffs.cut p) (B := filteredDiagram p)
    (fun X => Form.shOfHol_mapsTo X p)

def smoothLift :
    Cx.NatX (filteredDiagram p).cx.globalCx (forms .hol) :=
  (formsOfGlobal .hol).comp (filteredDiagram p).ι.global

lemma smoothLift_filtered (X : PlotCat.{0} .hol) (i : ℤ)
    (a : ((filteredDiagram p).cx.globalCx.obj (op X)).E i) :
    (Form.val (((smoothLift p).app (op X)).f i a)).IsFil p := by
  obtain ⟨b,hb⟩ := (Form.toGlobalFil_bijective X p i).surjective a
  change (Form.val ((Form.ofGlobal X).f i ((Form.shFil X p).ι.onGlobal.f i a))).IsFil p
  rw [← hb]
  change (Form.val ((Form.ofGlobal X).f i ((Form.toGlobal X).f i b.val))).IsFil p
  rw [Form.ofGlobal_toGlobal_apply]
  exact b.property

lemma smoothLift_square :
    (smoothInto .hol).comp (smoothLift p) =
      (filteredDiagram p).ι.rg.comp (filteredDiagram p).cx.intoRsections := by
  unfold smoothInto smoothLift
  rw [Cx.NatX.comp_assoc, ← Cx.NatX.comp_assoc (formsToGlobal .hol),
    formsToGlobal_ofGlobal,Cx.NatX.id_comp]
  exact (filteredDiagram p).ι.intoRsections

lemma filteredInto_qiso (X : PlotCat.{0} .hol) [CManifold X] [MetrizableSpace X] :
    ((filteredDiagram p).cx.intoRsections.app (op X)).Qiso :=
  letI := TopologicalSpace.metrizableSpaceMetric X
  (Form.soft_fil X p).qiso_intoRsections ⟨p,Form.shFil_isGE⟩

variable {K : Type} [Field K] (s : K →+* ℂ)
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)

def filteredComparison :
    Cx.NatX (HolF s p) ((AF).op ⋙ (filteredDiagram p).cx.Rsections) where
  app X := (Form.shOfHolFil ((AF).obj X.unop) p).rg
  naturality f := ((filteredArrow p).rg.whisker (AF).op).naturality f

def ordinaryComparison :
    Cx.NatX (Hol s) ((AF).op ⋙ smoothDerived .hol) :=
  holToDerived.whisker (AF).op

lemma filteredComparison_square :
    ((filteredDiagram p).ι.rg.whisker (AF).op).comp (filteredComparison p s) =
      (ordinaryComparison s).comp (Holinc s p) :=
  Cx.NatX.ext fun X => Form.derivedOfHol_fil ((AF).obj X.unop) p

lemma ordinaryComparison_augment :
    (ordinaryComparison s).comp (toHol s) = (smoothAugment .hol).whisker (AF).op :=
  congrArg (fun f => f.whisker (AF).op) holToDerived_augment

#print axioms filteredComparison_square
#print axioms smoothLift_filtered
#print axioms filteredInto_qiso
end AbsoluteHodge.Bridge.Disk.Shore.Compact
