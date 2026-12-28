module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Primitive
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.ParallelTransport
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
import OAI.NumberTheory.Transcendence.Geo.Log.SmoothPull
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.Analysis.ODE.Linear

/-!
# Explicit Betti marking
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

open AlgebraicGeometry Matrix Curves Filter
open GaussManin CategoryTheory Module Betti Cell
open scoped Topology Polynomial LaurentSeries

attribute [local instance 2500] Ring.toIntAlgebra AddCommGroup.toIntModule

variable {A B : Type} [CommRing A] [CommRing B]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {X : Cell (SchFT A)} {d : ℤ}

omit [DecidableEq n] [Fintype n] in
private theorem transportZ {M N V W : Type}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] {f : M →ₗ[ℤ] V} {g : N →ₗ[ℤ] W}
    {b : Basis n ℚ V} {c : Basis n ℚ W} (h : IntegralBasis f b)
    (u : M → N) (v : V →ₗ[ℤ] W) (hv : ∀ x, g (u x) = v (f x))
    (hu : Submodule.span ℤ (Set.range u) = ⊤) (hc : ∀ i, c i = v (b i)) :
    IntegralBasis g c :=
  h.transport u v hv hu hc

namespace GenericFiber
variable (A) in
structure Axis where
  B : Type
  [commRing : CommRing B]
  poly : B[X] →+* A
  ét : poly.Etale

namespace Axis

attribute [instance] commRing

open Polynomial LogFam LogSch

variable (a : Axis A)

abbrev t := a.poly Polynomial.X
abbrev const := a.poly.comp Polynomial.C
abbrev proj := unitsMap (Sp.map a.const)

def dt : a.proj.OneForm :=
  a.proj.family.diff.dx (spScalars _ a.t)

lemma fp : a.const.FinitePresentation :=
  RingHom.FinitePresentation.comp (by
    let := a.poly.toAlgebra
    have : Algebra.Etale a.B[X] A := a.ét
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance)
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

lemma chart (x : Sp A) :
    (Sp.map a.const).Chart x (fun _ : Unit => spScalars _ a.t x ()) := by
  rw [spScalars, Scheme.Hom.spSections_apply, Scheme.Hom.spStalk_apply,
    Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
  exact Sp.chart_map a.fp (a.ét.formallyEtale.formalChart_polynomial Polynomial.X (by simp)) x

lemma dt_basis (x : Sp A) :
    ∃ b : Basis Unit ((Sp A).Os x) ((a.proj.family.diff.stalk x).Omega),
      b () = a.dt x () := by
  have s : a.proj.IsStrict := unitsMap_strict _
  exact ⟨a.proj.family.strictBasis (s x) (a.chart x),
    a.proj.family.strictBasis_apply (s x) (a.chart x) ()⟩

variable {J : Type} [SmallCategory J]

lemma transv {F : J ⥤ SchFT A} (sm : ∀ j, Smooth (F.obj j).π) :
    Transverse (F ⋙ ofSFT _) a.proj a.dt := by
  constructor
  · intro x z
    obtain ⟨b,hb⟩ := a.dt_basis x
    have h := b.sum_repr z
    rw [Fintype.sum_unique, hb] at h
    exact ⟨_,h⟩
  · intro j
    refine unimodular_strict _ _ _ (unitsMap_strict _)
      (Scheme.Hom.smooth_iff_forall_smoothAt.mp (sm j)) (fun x => ?_)
    obtain ⟨b,hb⟩ := a.dt_basis x
    exact ⟨b.coord (), by rw [← hb]; simp⟩

variable (W : Cell J) {F : J ⥤ SchFT A}

def op (F : J ⥤ SchFT A) (d : ℤ) :
    AddMonoid.End ((W.map F).HN d) :=
  pullOp (W.mapN F d) (katz (F ⋙ ofSFT _) a.proj a.dt W d)

lemma op_eq (x) :
    W.mapN F d (a.op W F d x) =
      katz (F ⋙ ofSFT _) a.proj a.dt W d (W.mapN F d x) :=
  map_pullOp _ _ _

end Axis
end GenericFiber
end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative
