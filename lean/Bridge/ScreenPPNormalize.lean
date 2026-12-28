module
public import Bridge.GridProfiles
public import Bridge.ScreenPPDisplay
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.BandCompatibility
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan

/-! The grid chosen by the actual Archimedean chart reads the diagonal Hodge filtration whenever the polarized frames are controlled in the prescribed grading. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Filter
open Schanuel.MovingFlags LimitStates Arena Matrix FlagInterpolation SchwarzBounds
open IteratedPeriods

attribute [local instance] FullBandLaws.holds Arena.Facts.holds

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma std_complex (d : I → ℤ) : std (R := ℂ) d = standardFiltration d := by
  ext p x
  exact mem_std

lemma frame_shows {B : MumfordTate.Spec.Pairing I} {F : MumfordTate.Spec.Filtration I}
    {d g} (a : PolarizedFlagFrame B F d g) : Shows F d g :=
  ⟨a.isUnit, by rw [std_complex]; exact a.push⟩

open Groups in
lemma frame_mirror {B : MumfordTate.Spec.Pairing I} {F : MumfordTate.Spec.Filtration I}
    {d g} (a : PolarizedFlagFrame B F d g) (e : Antipodal B 0 F) :
    Shows F (fun i => 0-d i) (g.map (starRingEnd ℂ)) := by
  refine ⟨a.isUnit.map (starRingEnd ℂ).mapMatrix, ?_⟩
  have eq := (antipodal_iff_conjugateFiltration_eq a).mp e
  ext p v
  have aux (x : I → ℂ) : star ((g.map (starRingEnd ℂ)) *ᵥ x) = g *ᵥ star x := by
    have a : (g.map (starRingEnd ℂ)).map (starRingEnd ℂ) = g := by
      apply Matrix.ext; intro i j; exact star_star _
    exact (funext ((starRingEnd ℂ).map_mulVec (g.map (starRingEnd ℂ)) x)).trans
      (congrArg (fun M => M *ᵥ star x) a)
  have hc : v ∈ F p ↔ star v ∈ MumfordTate.Spec.push g
      (standardFiltration (fun i => 0-d i)) p := by
    rw [eq, mem_conjSub,star_star]
  rw [hc,std_complex]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨star x,fun i hi => by simp [hx i hi], (aux x).symm⟩
  · rintro ⟨x,hx,h⟩
    change g *ᵥ x = star v at h
    refine ⟨star x, fun i hi => by simp [hx i hi], ?_⟩
    apply star_injective
    change star ((g.map (starRingEnd ℂ)) *ᵥ star x) = star v
    rw [aux,star_star,h]

variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {b : MarkedBlock P I} {E : ArchChart b}
    {Q : PairGauge} {speed : ℕ → ℝ}

lemma normalized (t : Tint S k N) (h : E.Plays N)
    (grid : Grid.Core Q k N speed t.W) (y : ℕ → P.Y)
    (wt : I → ℤ) (H : ∀ (q : ℕ → I → ℤ) (g : ℕ → Matrix I I ℂ),
      (∀ i, PolarizedFlagFrame (E.B (y i)) (E.F (y i)) (q i) (g i)) →
        ControlledFrame k wt (matrixGerm S.U g))
    (R : ℕ → Region) [S.Brief R] :
    Raw.Shows (B := t.B) (fun i => E.deposit t.W i (R i) (y i))
       (t.obj R (.one wt (fuse S.U (E.F ∘ y)))).val := by
  choose q g hf he using fun j => cp_choice (W := t.W) h j (y j)
  have bounds : ∀ᶠ j in S.U, InScale N (q j) :=
    Eventually.of_forall fun j i => (frame_range h _ (hf j) i).1
  obtain ⟨r,_,hr⟩ := freeze_degree bounds
  have good (i : I) : (t.W.raw (r i,0-r i)).Good := by
    obtain ⟨j,hj⟩ := hr.exists
    exact grid.good (hj ▸ frame_range h _ (hf j) i)
  have units := Eventually.of_forall (f := (S.U : Filter ℕ)) fun j => (hf j).isUnit
  let fam := BandFamily.cfamily fun i => t.W.raw (r i,0-r i)
  have eq : ∀ᶠ j in S.U, fam.wire g j = E.cp t.W j (y j) := by
    filter_upwards [hr] with j hj
    rw [he,hj]
    rfl
  have hs := ((BandFamily.Shows.cfamily fun i => (good i).shows).wire units).of_eventuallyEq eq
  let F := fuse S.U (E.F ∘ y)
  have fit : Fits N F := fuse_fits (Eventually.of_forall fun i => h.fits (y i))
  have d : Shows F r (matrixGerm S.U g) := by
    apply fuse_shows
    filter_upwards [hr] with i hi
    rw [← hi]; exact frame_shows (hf i)
  have e : Shows F (fun i => 0-r i) ((matrixGerm S.U g).map (germMap S.U (starRingEnd ℂ))) := by
    change Shows F _ (matrixGerm S.U (fun i => (g i).map (starRingEnd ℂ)))
    apply fuse_shows
    filter_upwards [hr] with i hi
    rw [← hi]; exact frame_mirror (hf i) (h.antipodal _)
  change Raw.Shows _ (t.L.obj R (.one wt F))
  rw [Lamp.obj,t.lights.align g fit d e (H q g hf)]
  exact hs.restrict (fun i => (R i).all _)

end AbsoluteHodge.Bridge.PP
