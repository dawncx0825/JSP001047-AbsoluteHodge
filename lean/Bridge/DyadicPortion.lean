module
public import Bridge.DyadicRead
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs

/-! Finite-coefficient transport from a single class on a neighborhood
in the moving family. This is the torsion counterpart of portion_path. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Betti Disk Disk.Shore Cell
open Topology
attribute [local instance] ArtinKit.assembled
set_option maxHeartbeats 670000

variable {W : Hall} {Y : SchFT W.A} {i : ℤ} {N : ℕ} [NeZero N]
    {D : Set (Y.X.pt ℂ)}
    {P : Type} [TopologicalSpace P] (p : C(P,W.Mark))
    (hp : ∀ t, portion Y D (W.loc (p t)))
    {s t : P}
local notation "L" => (W.seat.comp W.loc)
local notation "A" => single Y

def finiteRead {y : W.Mark} (l : (single Y).Leg (W.port (W.loc y)))
    (v : l.cell.Het (ZMod N) i) : cohom (ZMod N) (Y.pt (L y)) i :=
  singleB (L y) (ZMod N) i Y ((A).relEB (ZMod N) i (L y) (l.stalk (ZMod N) i v))

theorem bijective_finiteRead {y : W.Mark} (l : (single Y).Leg (W.port (W.loc y))) :
    Function.Bijective (finiteRead (N := N) (i := i) (y := y) l) :=
  (singleB (L y) (ZMod N) i Y).bijective.comp
    ((Etale.bijective_relEB i N (L y)).comp (l.stalk _ _).bijective)

include hp in
theorem probe_read (v : cohom (ZMod N) D i) :
    ∃ b : (A).probeB ((L).comp p) (ZMod N) i, ∀ r,
      singleB (L (p r)) (ZMod N) i Y ((A).evB (ZMod N) i ((L).comp p) r rfl b) =
        pullH (ZMod N) (toPortion (hp r)) i v := by
  let f := (L).comp p
  let a : C((SFT.anProbe f).obj Y,D) :=
    ⟨fun z => ⟨z.val.1,hp z.val.2 ⟨z.val.1,z.property⟩⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let w := (singleS (SFT.anProbe f) (ZMod N) i Y).symm (pullH (ZMod N) a i v)
  refine ⟨w,fun r => ?_⟩
  let T := Functor.whiskerLeft (SFT.anOver (Sp W.A)) (SpaceOver.ev f r rfl)
  have he : singleB (L (p r)) (ZMod N) i Y ((single Y).evB (ZMod N) i f r rfl w) =
      pullH (ZMod N) (T.app Y).hom i (singleS (SFT.anProbe f) (ZMod N) i Y w) :=
    singleS_natS (SFT.anFunctor (L (p r))) (ZMod N) _ w
  erw [he,LinearEquiv.apply_symm_apply,← pullH_comp_apply]
  rfl

theorem transport_read (h : Etale.CompatibleCohomology (single Y))
    (l : (single Y).Leg (W.port (W.loc (p s))))
    (m : (single Y).Leg (W.port (W.loc (p t))))
    (γ : Path.Homotopic.Quotient s t)
    (v : cohom (ZMod N) D i) (b : l.cell.Het (ZMod N) i)
    (hb : finiteRead (y := p s) l b = pullH (ZMod N) (toPortion (hp s)) i v) :
    finiteRead (y := p t) m (h.transportHet N i l m (walk (p s) (p t)) b) =
      pullH (ZMod N) (toPortion (hp t)) i v := by
  obtain ⟨u,hu⟩ := probe_read p hp v
  have hs := (singleB (L (p s)) (ZMod N) i Y).injective (hb.trans (hu s).symm)
  have route : walk (p s) (p t) = Arch.path (.id _) (γ.map ((L).comp p)) := by
    rw [walk_eq (γ.map p),Hall.sail,Arch.path_map,Arch.path_map,Arch.path_map]
    rfl
  unfold finiteRead
  rw [← h.transport_stalk N i l m (walk (p s) (p t)) b]
  erw [route,h.walk N i (γ.map ((L).comp p)) (l.stalk _ _ b),hs]
  exact (congrArg (singleB (L (p t)) (ZMod N) i Y)
    (h.solid.tr_map_ev (ZMod N) i ((L).comp p) γ u)).trans (hu t)

variable {H : Hall} {C : Cage H} {Z : SchFT C.W.A} (T : C.TangentialMarking)
    {O : Set (Z.X.pt ℂ)}

theorem sector_read (ad : Compatible (single Z)) (h : Etale.LisseCohomology (single Z))
    {r : ℝ} (pos : 0 < r) (small : r ≤ C.r (H.loc H.zero))
    (hd : ∀ z ∈ sector r, portion Z O (C.W.loc (T.atZ H.zero z)))
    {z w : ℂ} (hz : z ∈ sector r) (hw : w ∈ sector r)
    (l : (single Z).Leg (C.W.port (C.W.loc (T.atZ H.zero z))))
    (m : (single Z).Leg (C.W.port (C.W.loc (T.atZ H.zero w))))
    (v : cohom (ZMod N) O i) (b : l.cell.Het (ZMod N) i)
    (hb : finiteRead (y := T.atZ H.zero z) l b = pullH (ZMod N) (toPortion (hd z hz)) i v) :
    finiteRead (y := T.atZ H.zero w) m
      (h.transportHet N i l m (walk (T.atZ H.zero z) (T.atZ H.zero w)) b) =
      pullH (ZMod N) (toPortion (hd w hw)) i v := by
  let := BettiMarkingLaws.holds
  have good (y : sector r) : C.Good H.zero y.val := lt_of_lt_of_le y.property small
  let p : C(↥(sector r),C.W.Mark) := T.onSky.comp ⟨fun y => ⟨(H.zero,y.val),good y⟩,by fun_prop⟩
  have := sector_simplyConnected pos
  let a : sector r := ⟨z,hz⟩
  let d : sector r := ⟨w,hw⟩
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a d)
  have hp (y : sector r) : portion Z O (C.W.loc (p y)) := hd y.val y.property
  have hc : Etale.CompatibleCohomology (single Z) :=
    BettiMarkingLaws.sound C.W (BettiMarkingLaws.solid ad)
  exact transport_read (W := C.W) (Y := Z) (D := O) (N := N) (i := i)
    (P := ↥(sector r)) p hp (s := a) (t := d) hc l m γ v b hb

#print axioms sector_read
end AbsoluteHodge.Bridge.Affine.Pencil
