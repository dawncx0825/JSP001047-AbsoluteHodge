module
public import Bridge.Scheme
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
import Mathlib.Topology.SeparatedMap

@[expose] public section
noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  (X : SchFT R)

/-- Both point functors remember exactly the same map from the affine
probe. They encode its compatibility with the base in different wrappers. -/
def asSchPt (f : R →+* A) : (asSch X).pt f ≃ X.pt (Sp.pt f) where
  toFun x := ⟨⟨x.left⟩, Scheme.pt.ext (Over.w x)⟩
  invFun y := Over.homMk y.val.hom (congrArg Scheme.pt.hom y.property)
  left_inv _ := rfl
  right_inv _ := rfl

theorem asSchPt_map (f : R →+* A) (g : A →+* B) (x : (asSch X).pt f) :
    (asSchPt X (g.comp f) ((asSch X).map g rfl x)).val = (asSchPt X f x).val.map g := rfl

variable {X} {Y : SchFT R}

def asSchMap (u : X ⟶ Y) : asSch X ⟶ asSch Y :=
  (Sch.fromOver R).map (Over.homMk (U := Over.mk X.π) (V := Over.mk Y.π) u.hom u.over)

theorem asSchPt_natural (u : X ⟶ Y) (f : R →+* A) (x : (asSch X).pt f) :
    asSchPt Y f ((asSchMap u).app f x) = u.pt (asSchPt X f x) := rfl

variable (X)

/-- Continuity can be tested on points over continuous function rings.
Every such test is an affine map evaluated at its complex points. -/
theorem continuous_asSchPt (f : R →+* ℂ) : Continuous (asSchPt X f) := by
  apply (Sch.continuous_iff_plotEval _).mpr
  intro Z _ x
  have hc : Continuous (fun z : Z => Sp.pt (ContinuousMap.evalAlgHom ℂ ℂ z).toRingHom) :=
    Sp.continuous_pt_iff.mpr fun a => a.continuous
  apply Continuous.subtype_mk
  exact x.left.continuous_pt.comp hc

/-- The closed diagonal of the original scheme separates points in every
analytic fiber. This proof uses the topological embedding of the pullback. -/
theorem fiber_t2 (f : R →+* ℂ) : T2Space (X.pt (Sp.pt f)) := by
  have pb := IsPullback.of_hasPullback X.π X.π
  let e : (pullback X.π X.π).pt ℂ ≃ₜ Function.Pullback X.π.pt X.π.pt :=
    pb.isEmbedding_pt.toHomeomorph.trans (.setCongr pb.range_pt)
  have he : toPullbackDiag (X.π.pt : X.X.pt ℂ → _) =
      e ∘ (pullback.diagonal X.π).pt := by
    funext x
    apply Subtype.ext
    change (x,x) = ((pullback.fst X.π X.π).pt ((pullback.diagonal X.π).pt x),
      (pullback.snd X.π X.π).pt ((pullback.diagonal X.π).pt x))
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, pullback.diagonal_fst,
      pullback.diagonal_snd, Scheme.pt.pt_id]
  have sep : IsSeparatedMap (X.π.pt : X.X.pt ℂ → _) := by
    rw [isSeparatedMap_iff_isClosedEmbedding, he]
    exact e.isClosedEmbedding.comp (pullback.diagonal X.π).isClosedEmbedding_pt
  exact ⟨fun x y => sep.comp_right continuous_subtype_val Subtype.val_injective x y
    (x.property.trans y.property.symm)⟩

/-- Comparison of complex fibers as topological spaces. -/
def asQPHomeo (hs : Smooth X.π) (hp : IsProjective X.π) (f : R →+* ℂ) :
    (asQP X hs hp).pt f ≃ₜ X.pt (Sp.pt f) := by
  have := asQP_proj X hs hp
  have := fiber_t2 X f
  let e : (asQP X hs hp).pt f ≃ X.pt (Sp.pt f) := asSchPt X f
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_asSchPt X f)

theorem asQPHomeo_apply (hs : Smooth X.π) (hp : IsProjective X.π) (f : R →+* ℂ)
    (x : (asQP X hs hp).pt f) : asQPHomeo X hs hp f x = asSchPt X f x := rfl

variable {X}

def asQPMap (u : X ⟶ Y) (hs : Smooth X.π) (hp : IsProjective X.π)
    (hs' : Smooth Y.π) (hp' : IsProjective Y.π) : asQP X hs hp ⟶ asQP Y hs' hp' :=
  ⟨asSchMap u⟩

theorem asQPHomeo_natural (u : X ⟶ Y) (hs : Smooth X.π) (hp : IsProjective X.π)
    (hs' : Smooth Y.π) (hp' : IsProjective Y.π) (f : R →+* ℂ)
    (x : (asQP X hs hp).pt f) :
    asQPHomeo Y hs' hp' f ((asQPMap u hs hp hs' hp').pt f x) =
      u.pt (asQPHomeo X hs hp f x) := rfl

end AbsoluteHodge.Bridge
