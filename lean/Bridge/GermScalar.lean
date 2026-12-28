module
public import OAI.NumberTheory.Transcendence.Geo.An.HolSheaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Unit

/-! Pull holomorphic function germs in plot coordinates back to smooth
degree-zero germs in a Plate scene. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence.Analytic
open Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots Y]
  (C : Scene X) (e : X ≃ₜ Y)
  (h : ∀ x (u : Y → ℂ), HolAt u (e x) → C.HolAt (Salon ℂ) (u ∘ e) x)
  (x : X)

def scalarGerm (a : HolOs (e x)) : C.deRham.stalk x :=
  C.germ x (C.fn (a.rep ∘ e))

theorem scalarGerm_holGerm {u : Y → ℂ} (hu : HolAt u (e x)) :
    scalarGerm C e x (holGerm (e x) u) = C.germ x (C.fn (u ∘ e)) :=
  (C.agree_fn.mpr ((rep_holGerm hu).comp_tendsto (e.continuous.tendsto x))).germ

theorem scalarGerm_deg (a : HolOs (e x)) :
    (C.deRham.stalk x).Deg 0 (scalarGerm C e x a) :=
  (C.deg_fn _).germ _

theorem scalarGerm_const (z : ℂ) :
    scalarGerm C e x (algebraMap ℂ _ z) = C.deRhamUnit x z := by
  rw [← holGerm_const, scalarGerm_holGerm C e x regAt_const, C.deRhamUnit_germ]
  exact congrArg (C.germ x) (C.fn_const z)

theorem scalarGerm_one :
    scalarGerm C e x 1 = C.germ x 1 := by
  simpa [C.deRhamUnit_germ] using scalarGerm_const C e x 1

theorem scalarGerm_zero :
    scalarGerm C e x 0 = 0 := by
  simpa using scalarGerm_const C e x 0

include h

theorem scalarGerm_add (a b : HolOs (e x)) :
    scalarGerm C e x (a+b) = scalarGerm C e x a + scalarGerm C e x b := by
  have ha := a.holAt_rep
  have hb := b.holAt_rep
  rw [← a.holGerm_rep, ← b.holGerm_rep, ← holGerm_add ha hb,
    scalarGerm_holGerm C e x (ha.add hb), scalarGerm_holGerm C e x ha,
    scalarGerm_holGerm C e x hb]
  change C.germ x (C.fn (a.rep ∘ e + b.rep ∘ e)) = _
  rw [map_add]
  exact C.pre.germ_add (h x _ ha).smooth.good_fn (h x _ hb).smooth.good_fn

theorem scalarGerm_mul (a b : HolOs (e x)) :
    scalarGerm C e x (a*b) =
      C.deRhamCup x (scalarGerm C e x a) (scalarGerm C e x b) := by
  have ha := a.holAt_rep
  have hb := b.holAt_rep
  rw [← a.holGerm_rep, ← b.holGerm_rep, ← holGerm_mul ha hb,
    scalarGerm_holGerm C e x (ha.mul hb), scalarGerm_holGerm C e x ha,
    scalarGerm_holGerm C e x hb,
    C.deRhamCup_germ (h x _ ha).smooth.good_fn (h x _ hb).smooth.good_fn]
  exact congrArg (C.germ x) (map_mul C.fn (a.rep ∘ e) (b.rep ∘ e))

theorem scalarGerm_d {u : Y → ℂ} (hu : HolAt u (e x)) :
    (C.deRham.stalk x).d (scalarGerm C e x (holGerm (e x) u)) =
      C.germ x (C.df (u ∘ e)) := by
  rw [scalarGerm_holGerm C e x hu, C.d_germ (h x u hu).smooth.good_fn]
  rfl

theorem scalarGerm_good {s : (HolSheaf Y).Raw} (hs : (HolSheaf Y).RegAt (e x) s) :
    C.deRham.Good x (fun z => scalarGerm C e z (s (e z))) := by
  obtain ⟨u,hu,he⟩ := HolSheaf.regAt_iff.mp hs
  apply (h x u hu).smooth.good_fn.germ.congr
  filter_upwards [(e.continuous.tendsto x).eventually (hu.eventually.and he)] with y hy
  rw [← hy.2, scalarGerm_holGerm C e y hy.1]

theorem scalarGerm_injective : Function.Injective (scalarGerm C e x) := by
  intro a b he
  have he' := (C.germ_eq (h x _ a.holAt_rep).smooth.good_fn
    (h x _ b.holAt_rep).smooth.good_fn).mp he
  apply HolOs.ext_rep
  have h' := ((C.agree_fn.mp he').comp_tendsto
    (show Tendsto e.symm (𝓝 (e x)) (𝓝 x) by simpa using e.symm.continuous.tendsto (e x)))
  simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using h'

end AbsoluteHodge.Bridge.SmoothPeriod
