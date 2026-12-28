module
public import Bridge.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Betti.Comparison

/-! The degreewise sheaf, global sections and flabbiness of cubical cochains. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Filter Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def degreeGerms (A : Sheaf X) (i : ℤ) :
    SheetGerms (fun x => (degree (A.stalk x)).E i) where
  RegAt x s := A.Good x (fun z => term (A.stalk z) i (s z))
  congr h e := h.congr (e.mono fun _ h' => congrArg _ h')
  eventually h := h.eventually
  exists_regAt {x} v := by
    obtain ⟨s, hs, ds, e⟩ := A.realize_deg (term_deg (A := A.stalk x) v)
    exact ⟨fun y => (⟨s y, ds y⟩ : (A.stalk y).slice i), hs, Subtype.ext e⟩
  local_eq hs ht he :=
    (hs.eq ht (congrArg _ he)).mono fun _ h => Subtype.ext h

def degreeSheaf (A : Sheaf X) : CxSh (TopSite X) where
  stalk x := degree (A.stalk x)
  sheets i := (degreeGerms A i).sheets
  additive i := {
    zero := Sheets.global_of_regAt fun x =>
      ((degreeGerms A i).regAt_sheets).mpr (A.good_zero x)
    add := Sheets.map₂_of_regAt fun _ _ _ h k =>
      ((degreeGerms A i).regAt_sheets).mpr
        (A.good_add (((degreeGerms A i).regAt_sheets).mp h)
          (((degreeGerms A i).regAt_sheets).mp k))
    neg := Sheets.map_of_regAt fun _ _ h =>
      ((degreeGerms A i).regAt_sheets).mpr (A.good_neg (((degreeGerms A i).regAt_sheets).mp h)) }
  d_map {i j} _ := Sheets.map_of_regAt fun _ _ h =>
    ((degreeGerms A j).regAt_sheets).mpr (A.good_d (((degreeGerms A i).regAt_sheets).mp h))

theorem degree_regAt {A : Sheaf X} {i : ℤ} {x : X}
    {s : ∀ y, ((degreeSheaf A).stalk y).E i} :
    ((degreeSheaf A).sheets i).RegAt x s ↔
    A.Good x (fun y => term (A.stalk y) i (s y)) :=
  (degreeGerms A i).regAt_sheets

theorem degreeSheaf_bounded (A : Sheaf X) : (degreeSheaf A).BoundedBelow := by
  obtain ⟨i, hi⟩ := A.bdd
  exact ⟨i, fun x => degree_isGE (hi x)⟩

def degreeGlobal (A : Sheaf X) : (degree A.Γ).Hom (degreeSheaf A).globalCx :=
  CxSh.toSection _ _ (fun x _ => degreeMap (A.eval x))
    (fun i c => Sheets.map_from_const fun _ => Sheets.global_of_regAt fun x =>
      degree_regAt.mpr (Sheaf.Sections.good (term A.Γ i c) x))

theorem degreeGlobal_bijective (A : Sheaf X) (i : ℤ) :
    Function.Bijective ((degreeGlobal A).f i) := by
  constructor
  · intro s t h
    apply Subtype.ext
    apply Sheaf.Γ.ext
    intro x
    exact congrArg (fun a => term (A.stalk x) i
      (((degreeSheaf A).sectionEval _ x ()).f i a)) h
  · intro t
    let s := fun x : X => ((degreeSheaf A).sectionEval (Sh.const (TopSite X) Unit) x ()).f i t
    have hs : ((degreeSheaf A).sheets i).Global s :=
      ((degreeSheaf A).map_sectionEval t).global (Sheets.global_const _ ())
    let u : A.Γ := Sheaf.Γ.mk (fun x => term (A.stalk x) i (s x))
      (fun x => degree_regAt.mp (hs.regAt x)) (DG.joint_of_deg i fun _ => term_deg _)
    have hu : A.Γ.Deg i u := (Sheaf.Γ.deg_iff _).mpr fun _ => term_deg _
    exact ⟨(⟨u, hu⟩ : A.Γ.slice i), CxSh.section_ext fun _ _ => rfl⟩

theorem degreeSheaf_flabby (A : Sheaf X)
    (h : ∀ W : Set X, Function.Surjective (A.res W)) : (degreeSheaf A).Flabby := by
  intro i
  apply Sheets.flabby_of_regOn
  intro W _ s hs
  let u : A.ΓOn W := Sheaf.Γ.mk (fun x : W => term (A.stalk x) i (s x))
    (fun x => (degree_regAt.mp (hs x.property)).pull (.subtype W))
    (DG.joint_of_deg i fun _ => term_deg _)
  obtain ⟨a, ha⟩ := h W u
  let v : A.Γ.slice i := ⟨_, A.Γ.deg_part i a⟩
  refine ⟨fun x => (degreeMap (A.eval x)).f i v,
    Sheets.global_of_regAt fun x => degree_regAt.mpr (Sheaf.Sections.good v.val x), ?_⟩
  intro x hx
  apply Subtype.ext
  change (A.stalk x).part i (a x) = term (A.stalk x) i (s x)
  have e : a x = term (A.stalk x) i (s x) := DFunLike.congr_fun ha (⟨x,hx⟩ : W)
  rw [e, (term_deg (A := A.stalk x) (s x)).eq]

end AbsoluteHodge.Bridge
