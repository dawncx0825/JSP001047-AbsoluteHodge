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

namespace OAI.NumberTheory.Transcendence.Geo.MixedLog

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

lemma u_co : (u s).comp (co s) = b s := by
  have e : PlotCat.holToSmooth.cxHom.comp PlotCat.holConst.single =
      (PlotCat.smoothConst _).single := by
    apply Coeffs.Hom.arrow_injective
    rw [Coeffs.Hom.comp_arrow]
    refine PlotCat.holToSmooth_const.single.trans ?_
    change Coeffs.Arrow.comp _ (Coeffs.Arrow.const (Sites.Map.id _)
      (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
    rw [Cx.single.map_id, Coeffs.Arrow.const_id, Coeffs.Arrow.comp_id]
  exact congrArg (fun t => Coeffs.Hom.pre t (onOpen s)) e

attribute [local irreducible]
  CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

lemma u_qiso : (u s).rg.Qiso :=
  fun Y => (Form.shOfHol_qiso (Y.unop.U.pt (Sp.pt s))).rg

lemma pure [LogPurity] : Coeffs.Log.PureOpen (w s) (j s) (a s) (σ s) (b s) (c s) where
  nonneg Y := Form.sh_isGE (Y.U.pt (Sp.pt s))
  nonnegB _ _ := Cx.single.isGE
  invol := invol s
  base := a_base s
  comm := comm s
  qiso Y := Form.shConst_qiso (Y.U.pt (Sp.pt s))
  opposed Y := LogPurity.opposed Y (Sp.pt s)

/-- Package the consequences. -/
structure Outcome {J : Type*} [Category* J] (I : Integrator J)
    {L H B : J ⥤ Cx} {F : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (F p) L)
    (co : Cx.NatX B H) (c : Cx.NatX B B) (t : FilTest B) : Prop where
  inj_F (p n) : Injective (I.hmap (inc p) n)
  inj_W (w n) : Injective (I.hmap (t.inc w) n)
  identify {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℤ}
    (e : V ≃+ I.H n B) (κ : V → V)
    {W P Q : ℤ → Submodule ℂ V}
    (hw : ∀ w x, x ∈ W w ↔ ∃ y, I.hmap (t.inc w) n y = I.hmap t.via n (e x))
    (hp : ∀ p x z, I.hmap log n z = I.hmap co n (e x) →
      (x ∈ P p ↔ ∃ y, I.hmap (inc p) n y = z))
    (hk : ∀ x, I.hmap c n (e x) = e (κ x))
    (hq : ∀ p x, x ∈ Q p ↔ κ x ∈ P p) :
    Groups.IsOpposed W P Q



private abbrev Cells {J : Type*} [Category* J] (S : SheafTheory) (Y : J ⥤ DiffSpace) :=
  Σ D : Coeffs.{0,0} (DiffSpace.sites Y), D.Hom (S.coeffs Y)

private theorem preCut {J : Type*} [Category* J] (S : SheafTheory) (Y : J ⥤ DiffSpace) (p : ℤ) :
    (⟨(S.cut p).sh.coeffs Y, (S.cut p).ι.hom.pre Y⟩ : Cells S Y) =
      ⟨((S.coeffs Y).cut p).cx, ((S.coeffs Y).cut p).ι⟩ := rfl

private theorem natHEq {J : Type*} [Category* J] {F G F' G' : J ⥤ Cx.{0}}
    {u : Cx.NatX F G} {v : Cx.NatX F' G'} (ef : F = F') (eg : G = G')
    (h : ∀ i, HEq (u.app i) (v.app i)) : HEq u v := by
  cases ef
  cases eg
  exact heq_of_eq (Cx.NatX.ext fun i => eq_of_heq (h i))

private theorem evalHom {J : Type*} [Category* J] {T S : SheafTheory}
    (u : T.Hom S) (Y : J ⥤ DiffSpace) :
    HEq (u.hyper.eval Y) (u.hom.pre Y).rg :=
  natHEq (T.hyper_eval Y) (S.hyper_eval Y) (fun _ => HEq.rfl)

private theorem evalNat {J : Type*} [Category* J] (S : SheafTheory)
    {X Y : J ⥤ DiffSpace} (η : X ⟶ Y) :
    HEq (S.hyper.nat η) (S.nat η).rg :=
  natHEq (S.hyper_eval Y) (S.hyper_eval X) (fun _ => HEq.rfl)

private theorem cellEq {J : Type*} [Category* J] {S : SheafTheory} {Y : J ⥤ DiffSpace}
    {a b : Cells S Y} (e : a = b) : HEq a.2.rg b.2.rg := by cases e; rfl

private theorem cutEq {J : Type*} [Category* J] (S : SheafTheory) (Y : J ⥤ DiffSpace) (p : ℤ) :
    HEq ((S.cut p).ι.hyper.eval Y) ((S.coeffs Y).cut p).ι.rg :=
  HEq.trans (evalHom (S.cut p).ι Y) (cellEq (preCut S Y p))

private theorem cutObj {J : Type*} [Category* J] (S : SheafTheory) (Y : J ⥤ DiffSpace) (p : ℤ) :
    (S.cut p).sh.hyper.eval Y = ((S.coeffs Y).cut p).cx.Rsections :=
  ((S.cut p).sh.hyper_eval Y).trans
    (congrArg (fun d : Cells S Y => d.1.Rsections) (preCut S Y p))

private theorem transportRows {J : Type*} [Category* J] (I : Integrator J)
    {L H B L' H' : J ⥤ Cx.{0}} {F F' : ℤ → J ⥤ Cx.{0}}
    {a : Cx.NatX L H} {a' : Cx.NatX L' H'} {i : ∀ p, Cx.NatX (F p) L}
    {i' : ∀ p, Cx.NatX (F' p) L'}
    {co : Cx.NatX B H} {co' : Cx.NatX B H'} {c : Cx.NatX B B} {t : FilTest B}
    (el : L' = L) (eh : H' = H) (ef : F' = F)
    (e : HEq a' a) (f : ∀ p, HEq (i' p) (i p)) (ec : HEq co' co)
    (h : Outcome I a i co c t) :
    Outcome I a' i' co' c t := by
  cases el
  cases eh
  cases ef
  have ea := eq_of_heq e
  have ei := funext fun p => eq_of_heq (f p)
  have e' := eq_of_heq ec
  rw [ea, ei, e']
  exact h

private theorem outcome_hyper {J : Type*} [Category* J]
    (S : DiffSpace.SheafTheory) {X Y : J ⥤ DiffSpace}
    (η : X ⟶ Y) {I : Integrator Jᵒᵖ} {B : Jᵒᵖ ⥤ Cx.{0}}
    (co : Cx.NatX B (S.coeffs X).Rsections) (co' : Cx.NatX B (S.hyper.eval X))
    (ec : HEq co' co) (c : Cx.NatX B B) (t : FilTest B)
    (h : Outcome I (S.nat η).rg (fun p => ((S.coeffs Y).cut p).ι.rg) co c t) :
    Outcome I (S.hyper.nat η) (fun p => (S.cut p).ι.hyper.eval Y) co' c t :=
  transportRows I (L := (S.coeffs Y).Rsections) (H := (S.coeffs X).Rsections)
    (L' := S.hyper.eval Y) (H' := S.hyper.eval X)
    (a' := S.hyper.nat η) (a := (S.nat η).rg)
    (F := fun p => ((S.coeffs Y).cut p).cx.Rsections)
    (i := fun p => ((S.coeffs Y).cut p).ι.rg)
    (F' := fun p => (S.cut p).sh.hyper.eval Y)
    (i' := fun p => (S.cut p).ι.hyper.eval Y)
    (S.hyper_eval Y) (S.hyper_eval X) (funext (cutObj S Y))
    (evalNat S η) (cutEq S Y) ec h

variable [LogPurity] (I : Integrator (SNC K)ᵒᵖ)

section

attribute [local irreducible] L H R log u b co σ c

private theorem raw :
    Outcome I (log s).rg (fun p => ((L s).cut p).ι.rg)
      (co s).rg (c s).rg ((j s).weightTest (B s)) where
  inj_F := (pure s).injective_cut I
  inj_W := (pure s).injective_weight I
  identify {_} _ _ {n} e κ {_ _ _} hw hp hk hq := by
    refine (pure s).identify I e κ hw ?_ hk hq
    intro p x z g
    refine hp p x z ?_
    have hi : Injective (I.hmap (u s).rg n) := (I.qiso (u_qiso s) n).1
    rw [a, Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow, ← u_co,
      Coeffs.Hom.rg_comp, I.hmap_comp, I.hmap_comp] at g
    exact hi g

end

def conjugate : Cx.NatX ((anSites s).constants ℂ).Rsections
    ((anSites s).constants ℂ).Rsections :=
  (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg

omit [LogPurity] in
private lemma co_rg : HEq (restrictMap (toHol s)) (co s).rg := by
  refine natHEq ?_ ?_ (fun _ => HEq.rfl)
  · rfl
  · exact (deRham.hyper.eval_reindex (holSpaces s) (SnPair.openF (Sp K))).symm.trans
      (deRham.hyper_eval (SnPair.openF (Sp K) ⋙ holSpaces s))

omit [LogPurity] in
private lemma c_rg : (c s).rg = restrictMap (conjugate s) := rfl

omit [LogPurity] in
private lemma weight_test :
    (j s).weightTest (B s) = snTest ((anSites s).constants ℂ) := rfl

set_option maxHeartbeats 850000 in
theorem outcome :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (restrictMap (toHol s)) (restrictMap (conjugate s)) (snTest ((anSites s).constants ℂ)) := by
  rw [← c_rg, ← weight_test]
  exact outcome_hyper deRham (X := SnPair.openF (Sp K) ⋙ holSpaces s)
    (Y := logHolSpaces s) (spacesOpenHol s) (co s).rg (restrictMap (toHol s)) (co_rg s) (c s).rg
    ((j s).weightTest (B s)) (raw s I)

end OAI.NumberTheory.Transcendence.Geo.MixedLog
