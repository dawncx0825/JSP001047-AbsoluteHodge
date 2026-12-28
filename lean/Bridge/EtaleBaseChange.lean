module
public import Bridge.Cell
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-! Naturality of the Betti identification for a scheme map above a change
of base. In the point functor the base change simply composes ring maps. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

variable {K L : Type} [Field K] [Field L] (r : K →+* L)
    {X : SchFT K} {Y : SchFT L} (g : Y.X ⟶ X.X)
    (hg : g ≫ X.π = Y.π ≫ Sp.map r)
    (hs : Smooth X.π) (hp : IsProjective X.π)
    (hs' : Smooth Y.π) (hp' : IsProjective Y.π)

def asQPAlong : asQP Y hs' hp' ⟶ (asQP X hs hp).bc r where
  hom := {
    app := fun a y => Over.homMk (y.left ≫ g) (by
      change (y.left ≫ g) ≫ X.π = spMap (a.comp r)
      have hy : y.left ≫ Y.π = spMap a := Over.w y
      rw [Category.assoc]
      rw [hg, ← Category.assoc, hy, spMap_comp]
      rfl)
    naturality := fun i _ y => by
      apply Over.OverMorphism.ext
      exact Category.assoc (spMap i) y.left g }

variable (t : L →+* ℂ) (ht : (Sp.map r).pt (Sp.pt t) = Sp.pt (t.comp r))

theorem asQPAlong_pt (y : (asQP Y hs' hp').pt t) :
    asQPHomeo X hs hp (t.comp r) ((asQPAlong r g hg hs hp hs' hp').pt t y) =
      SFT.anAlong (Sp.map r) ht g hg (asQPHomeo Y hs' hp' t y) := rfl

variable (M : Type) [CommRing M] (i : ℤ)
    (v : ((asQP X hs hp).B (t.comp r) M).slice i)

theorem bettiHomeoLinear_along :
    bettiHomeoLinear Y hs' hp' t M i
      ((Sing.bPull ((asQPAlong r g hg hs hp hs' hp').pt t).hom.continuous M).slice i v) =
    (Sing.bPull (SFT.anAlong (Sp.map r) ht g hg).continuous M).slice i
      (bettiHomeoLinear X hs hp (t.comp r) M i v) := by
  apply Subtype.ext
  change Sing.bPull (asQPHomeo Y hs' hp' t).symm.continuous M
    (Sing.bPull ((asQPAlong r g hg hs hp hs' hp').pt t).hom.continuous M v.val) =
    Sing.bPull (SFT.anAlong (Sp.map r) ht g hg).continuous M
      (Sing.bPull (asQPHomeo X hs hp (t.comp r)).symm.continuous M v.val)
  rw [Sing.bPull_bPull, Sing.bPull_bPull]
  rfl

theorem cellBetti_along :
    cellBetti Y hs' hp' t M i
      ((Sing.bPull ((asQPAlong r g hg hs hp hs' hp').pt t).hom.continuous M).slice i v) =
    (Cell.Along.single (Sp.map r) g hg).pullB M i ht
      (cellBetti X hs hp (t.comp r) M i v) := by
  let := fiber_metrizable X hs hp (t.comp r)
  let := fiber_slc X hs hp (t.comp r)
  let := fiber_metrizable Y hs' hp' t
  let := fiber_slc Y hs' hp' t
  apply (Cell.singleB (Sp.pt t) M i Y).injective
  rw [Cell.Along.singleB_pullB]
  simp only [cellBetti, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    bettiHomeoLinear_along r g hg hs hp hs' hp' t ht M i v]
  exact Cubical.bettiLinear_pull M (SFT.anAlong (Sp.map r) ht g hg) i _

end AbsoluteHodge.Bridge
