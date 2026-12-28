module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Construction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields

public noncomputable section
namespace AbsoluteHodge.Polar
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Plate Common CategoryTheory AlgebraicGeometry Sing
open scoped Common.Analytic

/-- The smooth period of the Lefschetz operator is cup product by
the period of the Kähler form. -/
theorem per_lefschetz {Y : Type} [TopologicalSpace Y] {D : Scene Y}
    (g : Kahler D) (x : D.dR.H) :
    D.per (g.LHom.H x) =
      bCup Y ℂ (D.per (D.dR.cl g.form g.cycle_form)) (D.per x) := by
  rw [← Stage.per_dRCup]
  induction x using DG.H_induction with
  | cl x hx =>
    rw [g.LHom.H_cl, D.dRCup.H_cl]
    exact congrArg D.per (DG.cl_congr ((g.LHom_eq x).trans (g.L_def x)))

/-- A Kähler form has Betti degree two. -/
theorem per_deg_omega {Y : Type} [TopologicalSpace Y] {D : Scene Y}
    (g : Kahler D) :
    (Betti Y ℂ).Deg 2 (D.per (D.dR.cl g.form g.cycle_form)) := by
  apply D.per.deg₀
  have hd : D.dR.Deg 2 g.form := D.dR_deg_iff.mpr fun y => (g.herm y).deg
  exact hd.cl _

variable {R ι : Type} [CommRing R] [Fintype ι] {X : QP R} (r : R →+* ℂ)
  (u : X ⟶ QP.ps R ι) [Mono u.hom]

/-- The metric from a projective embedding is the pullback of the
ambient Fubini–Study metric. -/
theorem fs_pull :
    (X.scene r).pull ((QP.ps R ι).scene r).toStage (u.pt r)
      (Sch.NatHom.fs (𝟙 (PS R ι)) r).ω = (u.hom.fs r).ω := by
  funext x
  obtain ⟨i, hi⟩ := PS.Point.exists_inChart (u.hom.app r x)
  have hz := u.hom.holAt_spot hi
  have hw := Filter.Eventually.mono ((u.hom.isOpen_inChart r i).mem_nhds hi)
    (fun _ h => PS.coords_spot h)
  rw [Sch.NatHom.fs_omega, u.hom.fs_coords hz hw]
  exact Sch.NatHom.pull_fsForm (𝟙 (PS R ι)) (r := r) (u.hol_pt r x) hz hw

/-- The same ambient class works in every degree of the smooth de Rham
cohomology. No choice of a generator of rational H² is used. -/
theorem fs_cup :
    ∃ a : ((QP.ps R ι).B r ℂ).slice 2, ∀ x : (X.scene r).dR.H,
      (X.scene r).per ((u.hom.fs r).LHom.H x) =
        bCup (X.pt r) ℂ (bPull (u.cont r) ℂ a.val) ((X.scene r).per x) := by
  let g := Sch.NatHom.fs (𝟙 (PS R ι)) r
  let D := (QP.ps R ι).scene r
  let C := X.scene r
  let f := C.dRPull D.toStage (u.hol_pt r).smooth
  have he : f g.form = (u.hom.fs r).form := C.dR_ext (fs_pull r u)
  refine ⟨⟨D.per (D.dR.cl g.form g.cycle_form), DG.mem_slice.mpr (per_deg_omega g)⟩, ?_⟩
  intro x
  have h : C.per (C.dR.cl (u.hom.fs r).form (u.hom.fs r).cycle_form) =
      bPull (u.cont r) ℂ (D.per (D.dR.cl g.form g.cycle_form)) := by
    refine Eq.trans ?_ (C.per_dRPull D.toStage (u.hol_pt r).smooth _)
    rw [DG.Hom.H_cl]
    exact congrArg C.per (DG.cl_congr he.symm)
  rw [per_lefschetz]
  exact congrArg (fun t => bCup (X.pt r) ℂ t (C.per x)) h

/-- Every projective QP object admits such an embedding and metric. -/
theorem exists_fs_cup (X : QP R) (h : X.Proj) (b : R →+* Qbar) :
    ∃ (I : Type) (_ : Fintype I) (i : X ⟶ QP.ps R I),
      IsClosedImmersion i.hom.scheme.left ∧
      ∃ (g : Kahler (X.scene (arch b))) (a : ((QP.ps R I).B (arch b) ℂ).slice 2),
      ∀ x : (X.scene (arch b)).dR.H,
        (X.scene (arch b)).per (g.LHom.H x) =
          bCup (X.pt (arch b)) ℂ (bPull (i.cont (arch b)) ℂ a.val)
            ((X.scene (arch b)).per x) := by
  obtain ⟨I, hI, i, hi⟩ := h.exists_closed
  let := Fintype.ofFinite I
  have : Mono i.hom := (Sch.mono_scheme_iff _).mp inferInstance
  exact ⟨I, inferInstance, i, hi, i.hom.fs (arch b), fs_cup (arch b) i⟩

end AbsoluteHodge.Polar
