module
public import Bridge.GermCDGA
public import Bridge.Cubical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo
public import OAI.NumberTheory.Transcendence.Geo.Log.HolDiagram
public import OAI.NumberTheory.Transcendence.Geo.Log.UnitDlog

/-! Regularity of pullback on holomorphic differential forms, checked on functions. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic
open Filter Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable (M : Stage X)

/-- Regularity of a family of total smooth germs. -/
def germFamily : SheetGerms (fun x => germCDGA M x) where
  RegAt := M.deRham.Good
  congr h e := h.congr e
  eventually h := h.eventually
  exists_regAt v := M.deRham.realize v
  local_eq hs ht he := hs.eq ht he

theorem germRegAt {x : X} {s : ∀ z, germCDGA M z} :
    (germFamily M).sheets.RegAt x s ↔ M.deRham.Good x s :=
  (germFamily M).regAt_sheets

/-- All structure maps of the smooth de Rham algebra preserve regular sections.
Homogeneous germs are the equalizer of the corresponding projection and the identity. -/
def germCDGASh : CDGASh (TopSite X) where
  stalk := germCDGA M
  sheets := (germFamily M).sheets
  additive := {
    zero := Sheets.global_of_regAt fun x => (germRegAt M).mpr (M.deRham.good_zero x)
    add := Sheets.map₂_of_regAt fun _ _ _ h k =>
      (germRegAt M).mpr (((germRegAt M).mp h).add ((germRegAt M).mp k))
    neg := Sheets.map_of_regAt fun _ _ h =>
      (germRegAt M).mpr ((germRegAt M).mp h).neg }
  hasMul := {
    one := Sheets.global_of_regAt fun _ => (germRegAt M).mpr M.good_one.germ
    mul := Sheets.map₂_of_regAt fun _ _ _ h k =>
      (germRegAt M).mpr (M.deRhamCup.good ((germRegAt M).mp h) ((germRegAt M).mp k)) }
  open_deg i := by
    have h : (germFamily M).sheets.Map (germFamily M).sheets
        (fun x => (M.deRham.stalk x).part i) :=
      Sheets.map_of_regAt fun _ _ hs => (germRegAt M).mpr (((germRegAt M).mp hs).part i)
    exact (h.open_equal (Sheets.Map.id _)).congr fun _ _ => Iff.rfl
  map_sign := Sheets.map_of_regAt fun _ _ h =>
    (germRegAt M).mpr ((germRegAt M).mp h).odd
  map_d := Sheets.map_of_regAt fun _ _ h =>
    (germRegAt M).mpr ((germRegAt M).mp h).d

/-- Forget multiplication and read each homogeneous piece as a Plate slice. -/
def germToDegree : (germCDGASh M).cx.Hom (degreeSheaf M.deRham) where
  app x := {
    f i := {
      toFun := fun a => (⟨a.val, a.property⟩ : (M.deRham.stalk x).slice i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    comm := fun _ _ => rfl }
  map i := Sheets.map_of_regAt fun _ _ hs => degree_regAt.mpr
    ((germRegAt M).mp (((germCDGASh M).map_piece_val i).regAt hs))

variable [Plots Y] (C : Scene X) (e : X ≃ₜ Y)
  (f : ∀ x : X, ((holDiff Y).stalk (e x)).cdga.Hom (germCDGA C.toStage x))
  (hf : ∀ (x : X) {s : (HolSheaf Y).Raw}, (HolSheaf Y).RegAt (e x) s →
    C.deRham.Good x (fun z => (f z).f (((holDiff Y).stalk (e z)).of (s (e z)))))

include hf in
/-- It suffices to check regularity on holomorphic functions. -/
def germCDGAMap :
    CDGASh.Map (TopSite.map (⟨e, e.continuous⟩ : C(X, Y)))
      (holDiff Y).cdga (germCDGASh C.toStage) where
  app := f
  map := DiffSh.map_of_units (A := HolSheaf Y) (holDiff Y)
    (f := TopSite.map (⟨e, e.continuous⟩ : C(X, Y))) (T := germCDGASh C.toStage) f
    (Sheets.map_pull_iff.mpr fun x _ hs => (germRegAt C.toStage).mpr (hf x hs))

include hf in
/-- The chain map of sheaves from holomorphic to smooth forms. -/
def germArrow : (holDiff Y).cdga.cx.Arrow (degreeSheaf C.deRham) where
  base := TopSite.map (⟨e, e.continuous⟩ : C(X, Y))
  app x := ((germToDegree C.toStage).app x).comp (f x).cx
  map i := ((germToDegree C.toStage).map i).comp ((germCDGAMap C e f hf).map_piece i)

theorem germArrow_apply (x : X) (i : ℤ) (a : ((holDiff Y).cdga.stalk (e x)).cx.E i) :
    term (C.deRham.stalk x) i (((germArrow C e f hf).app x).f i a) = (f x).f a.val := rfl

end AbsoluteHodge.Bridge.SmoothPeriod
