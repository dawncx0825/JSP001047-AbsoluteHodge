module
public import Bridge.HolStep
public import Bridge.FilteredArrow
public import Bridge.GermRegular
public import Bridge.GermHol
public import Bridge.GermScalarHom
public import Bridge.Charts

/-! The filtered comparison of holomorphic forms with Plate smooth forms.
The construction uses the original complex point homeomorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic
open OAI.NumberTheory.Transcendence
open Analytic
namespace SmoothPeriod

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots Y]
  (C : Scene X) (e : X ≃ₜ Y)
  (h : ∀ x (u : Y → ℂ), HolAt u (e x) → C.HolAt (Salon ℂ) (u ∘ e) x)

def holArrow : (holo Y).Arrow (degreeSheaf C.deRham) :=
  germArrow C e (ofHol C e h) (by
    intro x s hs
    simp only [ofHol_of]
    exact ofHolOs_good C e h x hs)

theorem holArrow_unit :
    (holArrow C e h).comp (holoUnit Y).arrow =
      (unit C.toStage).arrow.comp (pullConst e) := by
  refine CxSh.Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm) fun x => ?_
  refine heq_of_eq (Cx.Hom.ext fun i a => Subtype.ext ?_)
  exact (ofHol_of C e h x (algebraMap ℂ _ (Cx.single.val a))).trans
    (ofHolOs_const C e h x _)

theorem holArrow_mem (p : ℤ) (x : X) (i : ℤ) (hi : p ≤ i)
    (a : ((holo Y).stalk ((holArrow C e h).base x)).E i) :
    term (C.deRham.stalk x) i (((holArrow C e h).app x).f i a) ∈ C.F p x :=
  germHol_filtered C e h x (ofHol C e h x) (ofHol_of C e h x) hi a.property

def holTransfer (p : ℤ) : HolTransfer C e p where
  total := holArrow C e h
  filtered := restrictCut (holArrow C e h) (C.F p) p (holArrow_mem C e h p)
  unit_eq := holArrow_unit C e h
  inc_eq := restrictCut_eq _ _ _ (holArrow_mem C e h p)

end SmoothPeriod

def schemeTransfer {K : Type} [Field K] (X : SchFT K) (hs : Smooth X.π)
    (hp : IsProjective X.π) (s : K →+* ℂ) (p : ℤ) :
    SmoothPeriod.HolTransfer ((asQP X hs hp).scene s) (asQPHomeo X hs hp s) p :=
  SmoothPeriod.holTransfer _ _ (fun _ _ => asQPHomeo_holAt X hs hp s) p

end AbsoluteHodge.Bridge
