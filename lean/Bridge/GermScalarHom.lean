module
public import Bridge.GermScalarChain
public import Bridge.GermCDGA
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormOfHol

/-! The universal map on holomorphic differentials. It lands in
Plate smooth germs through the scalar germ map and its differential. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic
open Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots Y]
  (C : Scene X) (e : X ≃ₜ Y)
  (h : ∀ x (u : Y → ℂ), HolAt u (e x) → C.HolAt (Salon ℂ) (u ∘ e) x)
  (x : X)

def ofHolOs : HolOs (e x) →+* germCDGA C.toStage x where
  toFun := scalarGerm C e x
  map_one' := scalarGerm_one C e x
  map_zero' := scalarGerm_zero C e x
  map_mul' := scalarGerm_mul C e h x
  map_add' := scalarGerm_add C e h x

theorem ofHolOs_apply (a : HolOs (e x)) :
    ofHolOs C e h x a = C.germ x (C.fn (a.rep ∘ e)) := rfl

theorem ofHolOs_holGerm {u : Y → ℂ} (hu : HolAt u (e x)) :
    ofHolOs C e h x (holGerm (e x) u) = C.germ x (C.fn (u ∘ e)) :=
  scalarGerm_holGerm C e x hu

theorem ofHolOs_mem (a : HolOs (e x)) :
    ofHolOs C e h x a ∈ (germCDGA C.toStage x).deg 0 :=
  scalarGerm_deg C e x a

theorem ofHolOs_const (z : ℂ) :
    ofHolOs C e h x (algebraMap ℂ _ z) = C.deRhamUnit x z :=
  scalarGerm_const C e x z

theorem ofHolOs_d {u : Y → ℂ} (hu : HolAt u (e x)) :
    (germCDGA C.toStage x).d (ofHolOs C e h x (holGerm (e x) u)) =
      C.germ x (C.df (u ∘ e)) :=
  scalarGerm_d C e h x hu

theorem ofHolOs_good {s : (HolSheaf Y).Raw} (hs : (HolSheaf Y).RegAt (e x) s) :
    C.deRham.Good x (fun z => ofHolOs C e h z (s (e z))) :=
  scalarGerm_good C e h x hs

theorem ofHolOs_injective : Function.Injective (ofHolOs C e h x) :=
  scalarGerm_injective C e h x

theorem d_ofHolOs_op {ι : Type} [Fintype ι] (v : ι → HolOs (e x)) {p : (ι → ℂ) → ℂ}
    (hp : AnalyticAt ℂ p (HolRing.value ∘ v)) :
    (germCDGA C.toStage x).d (ofHolOs C e h x (HolRing.op p v)) =
    ∑ i, ofHolOs C e h x (HolRing.op (HolRing.pd i p) v) *
      (germCDGA C.toStage x).d (ofHolOs C e h x (v i)) :=
  scalarGerm_chain C x e h v hp

def ofHolBase : HolOs (e x) →+* (germCDGA C.toStage x).deg0 :=
  (germCDGA C.toStage x).toDeg0 (ofHolOs C e h x) (ofHolOs_mem C e h x)

theorem ofHol_isMap :
    (holDiffStalk (e x)).IsMap (germCDGA C.toStage x) (ofHolOs C e h x)
      (fun u => (germCDGA C.toStage x).dlogUnit (Units.map (ofHolBase C e h x) u)) := by
  refine Diff.units_isMap _ (ofHolOs_mem C e h x) ?_ (fun k => False.elim k) ?_
  · rintro _ ⟨z,rfl⟩
    rw [ofHolOs_const]
    exact (germConstants C.toStage x z).property
  · rintro _ _ v _ ⟨p,hp,rfl,rfl⟩
    exact d_ofHolOs_op C e h x v hp

def ofHol : ((holDiff Y).stalk (e x)).cdga.Hom (germCDGA C.toStage x) :=
  (ofHol_isMap C e h x).lift

theorem ofHol_of (a : HolOs (e x)) :
    (ofHol C e h x).f (((holDiff Y).stalk (e x)).of a) = ofHolOs C e h x a :=
  (ofHol_isMap C e h x).lift_of _

theorem ofHol_Dx (a : HolOs (e x)) :
    (ofHol C e h x).f (((holDiff Y).stalk (e x)).Dx a) =
      (germCDGA C.toStage x).d (ofHolOs C e h x a) :=
  (ofHol_isMap C e h x).lift_Dx _

theorem ofHol_Dlog (a : (HolOs (e x))ˣ) :
    (ofHol C e h x).f (((holDiff Y).stalk (e x)).Dlog a) =
      (germCDGA C.toStage x).dlogUnit (Units.map (ofHolBase C e h x) a) :=
  (ofHol_isMap C e h x).lift_Dlog _

theorem ofHol_of_holGerm {u : Y → ℂ} (hu : HolAt u (e x)) :
    (ofHol C e h x).f (((holDiff Y).stalk (e x)).of (holGerm (e x) u)) =
      C.germ x (C.fn (u ∘ e)) :=
  (ofHol_of C e h x _).trans (ofHolOs_holGerm C e h x hu)

theorem ofHol_Dx_holGerm {u : Y → ℂ} (hu : HolAt u (e x)) :
    (ofHol C e h x).f (((holDiff Y).stalk (e x)).Dx (holGerm (e x) u)) =
      C.germ x (C.df (u ∘ e)) :=
  (ofHol_Dx C e h x _).trans (ofHolOs_d C e h x hu)

end AbsoluteHodge.Bridge.SmoothPeriod
