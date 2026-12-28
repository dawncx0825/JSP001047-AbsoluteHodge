module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLeray
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Mixed Hodge theory from logarithmic purity

Set up the comparison to smooth forms for the whole diagram
of good pairs. For any integrator we obtain strictness for F and
weights and a criterion for opposition via the unfiltered comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Geo.PeriodCut

open Analytic Deligne DiffSpace SnPair

attribute [local implicit_reducible] openF barF

variable {K : Type} [Field K] (s : K →+* ℂ)

abbrev T := (anSites s).pre (barF _)
abbrev S := (anSites s).pre (openF _)
abbrev B : Coeffs (S s) := (S s).constants ℂ
abbrev j : (S s).Map (T s) := (anSites s).preMap (snOpen _)

@[implicit_reducible] def L : Coeffs (T s) :=
  deRham.coeffs (logHolSpaces s)

def w : (L s).WFil := weightCoeffs _

open AlgebraicGeometry
abbrev onOpen := openF _ ⋙ SFT.anPlotFunctor (Sp.pt s)

@[implicit_reducible] def H : Coeffs (S s) :=
  deRham.coeffs (SnPair.openF _ ⋙ holSpaces s)

@[implicit_reducible] def R : Coeffs (S s) :=
  (PlotCat.smoothCoeffs .hol).pre (onOpen s)

def log : (L s).Arrow (H s) :=
  deRham.nat (spacesOpenHol s)

def u : (H s).Hom (R s) :=
  PlotCat.holToSmooth.cxHom.pre (onOpen s)

def a : (L s).Arrow (R s) :=
  (u s).arrow.comp (log s)

def co : (B s).Hom (H s) :=
  PlotCat.holConst.single.pre (onOpen s)

def b : (B s).Hom (R s) :=
  (PlotCat.smoothConst _).single.pre (onOpen s)

def σ : (R s).Hom (R s) :=
  (PlotCat.smoothBar _).cxHom.pre (onOpen s)

def c : (B s).Hom (B s) :=
  Coeffs.Hom.const _ (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)

lemma log_base : (log s).base = j s := rfl

lemma a_base : (a s).base = j s :=
  (Sites.Map.comp_id (log s).base).trans (log_base s)

lemma invol : (σ s).comp (σ s) = Coeffs.Hom.id _ :=
  congrArg (fun t => (CDGACoeffs.Map.cxHom t).pre (onOpen s)) (PlotCat.smoothBar_twice _)

lemma comm : (σ s).comp (b s) = (b s).comp (c s) := by
  apply Coeffs.Hom.arrow_injective
  rw [Coeffs.Hom.comp_arrow,Coeffs.Hom.comp_arrow]
  exact congrArg (fun t => Coeffs.Arrow.pre t (onOpen s)) (PlotCat.smoothBar_const _).single

lemma pure [LogPurity] : Coeffs.Log.PureOpen (w s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := LogPurity.opposed Y (Sp.pt s)


section
variable {J : Type*} [Category* J] (D : DiffSpace.SheafTheory) (Y : J ⥤ DiffSpace) (p : ℤ)
private def withCut : Cx.NatX ((D.cut p).sh.hyper.eval Y)
    (((D.coeffs Y).cut p).cx.Rsections) where
  app _ := Cx.Hom.id _
  naturality _ := rfl

private def noCut : Cx.NatX (D.hyper.eval Y) ((D.coeffs Y).Rsections) where
  app _ := Cx.Hom.id _
  naturality _ := rfl

private theorem withCut_qiso : (withCut D Y p).Qiso := fun _ => Cx.Hom.qiso_id

private theorem inc_square :
    (noCut D Y).comp ((D.cut p).ι.hyper.eval Y) =
      ((D.coeffs Y).cut p).ι.rg.comp (withCut D Y p) :=
  Cx.NatX.ext fun _ => rfl

private theorem cut_hyper (I : Integrator Jᵒᵖ) (n : ℤ)
    (h : Injective (I.hmap ((D.coeffs Y).cut p).ι.rg n)) :
    Injective (I.hmap ((D.cut p).ι.hyper.eval Y) n) := by
  intro x y e
  apply (I.qiso (withCut_qiso D Y p) n).injective
  apply h
  rw [← I.hmap_square (inc_square D Y p), e, I.hmap_square (inc_square D Y p)]

end

theorem inj_F [LogPurity] (I : Integrator (SNC K)ᵒᵖ) (p n : ℤ) :
    Injective (I.hmap (LogHolinc s p) n) :=
  cut_hyper deRham (logHolSpaces s) p I n ((pure s).injective_cut I p n)

end OAI.NumberTheory.Transcendence.Geo.PeriodCut
