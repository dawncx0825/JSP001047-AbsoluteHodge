module
public import Bridge.Cell
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

public import Bridge.EtalePadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt

/-! Ring-base versions of EtaleBaseChange and FiberGal. The target
of the complex point remains an algebraically closed field. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate.RingFiber
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence

section
variable {K L : Type} [CommRing K] [Field L] (r : K →+* L)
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


end
variable {K : Type} [CommRing K] (Z : QP K)
variable {L : Type} [Field L] [IsAlgClosed L] (r : K →+* L)
    (Y : SchFT L) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (f : asQP Y hs hp ⟶ Z.bc r) (t t' : L →+* ℂ) (i : ℤ) (p : ℕ) [Fact p.Prime]
local instance artinFiber : ArtinKit := ArtinKit.assembled
local notation "D" => Cell.single Y
local notation "P" => ℚ_[p]

def fiberMap : (Z.B (t.comp r) P).slice i →ₗ[P] (D).ET p i :=
  ((D).jspBETIso (Sp.pt t) p i).toLinearMap.comp
    ((cellBetti Y hs hp t P i).toLinearMap.comp
      ((Sing.bPull_linear (f.pt t).hom.continuous P P).slice i))

theorem fiberMap_gal (x : (Z.B (t.comp r) P).slice i) :
    fiberMap Z r Y hs hp f t' i p ((Z.gal P r t t').slice i x) =
      fiberMap Z r Y hs hp f t i p x := by
  let y := (Sing.bPull (f.pt t).hom.continuous P).slice i x
  have h : (Sing.bPull (f.pt t').hom.continuous P).slice i ((Z.gal P r t t').slice i x) =
      ((asQP Y hs hp).gal P (.id L) t t').slice i y :=
    Subtype.ext (QP.gal_B (RingHom.id L) t t' P f x.val).symm
  have he := transport_padic t t' i Y hs hp p (cellBetti Y hs hp t P i y)
  unfold transport at he
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at he
  exact (congrArg (fun z => (D).jspBETIso (Sp.pt t') p i (cellBetti Y hs hp t' P i z)) h).trans he


#print axioms cellBetti_along
#print axioms fiberMap_gal
end AbsoluteHodge.Bridge.RankTest.Tate.RingFiber
