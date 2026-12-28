module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmega
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPAction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPDR

/-! Operations through the comparison to log de Rham. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave LogFam

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.trunc
  Coeffs.Arrow.hcell CxSh.Arrow.rg CxSh.god CxSh.Hom.rg

variable (p : ℕ) [Fact p.Prime]

abbrev Ωc : Coef (sites (snF p)) :=
  fun _ => coeffs (snF p)

abbrev Ωbc : Coef (sites (snF p)) :=
  fun L => (snBrutal p L).cdga.cx

abbrev Ωres (g : GQp p) :=
  omegaMap (permits p) (permits_sn (snBC g)) g.toRingHom (snTwist g)

abbrev aΩ : CAction snBC (Ωc p) where
  res _ g := (snTwist g).coeffArrow
  cup _ := (forms (snF p)).cup

abbrev aΩb : CAction snBC (Ωbc p) where
  res h g := ((Ωres p g).truncMap h).arrow.cxOver (snBC g)
  cup L := (snBrutal p L).cdga.cup

abbrev truncC : (Ωc p).Map (Ωbc p) :=
  fun L => ((snOmega p).toTrunc L).arrow.cdga.cx

abbrev basicC : (Sc p).Map (Ωbc p) :=
  fun L => (snBasic p L).arrow.cdga.cx

lemma truncC_maps : CMaps (aΩ p) (aΩb p) (truncC p) where
  cup L := ((snOmega p).toTrunc L).arrow.cdga.cup
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (u := (Ωres p g).arrow)
    (v := (((snOmega p).toTrunc K).reindex (snBC g)).arrow)
    (w := ((snOmega p).toTrunc L).arrow)
    (x := ((Ωres p g).truncMap h).arrow) (by
      rw [TrayCoeffs.reindex_toTrunc]
      exact (omega_trunc_sq (permits p) (permits_sn (snBC g)) g.toRingHom (snTwist g) h).symm)

lemma basicC_maps : CMaps (aS p) (aΩb p) (basicC p) where
  cup L := (snBasic p L).arrow.cdga.cup
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (v := ((snBasic p K).reindex (snBC g)).arrow) (by
      rw [snBasic_reindex]
      exact (omega_sq _ _ g.toRingHom (snTwist g) h).symm)

abbrev ΩSeries := (Ωbc p).rg
abbrev ωAct := (aΩb p).rg

abbrev snTruncate := (truncC p).rg
abbrev snBasicMap : (SSeries p).Map (ΩSeries p) := (basicC p).rg

lemma basic_preserves : Preserves (sAct p) (ωAct p) (snBasicMap p) :=
  (basicC_maps p).preserves

lemma snBasic_qiso [Tray.Poincare.{0}] (L : ℕ) : (snBasicMap p L).Qiso := by
  have h : (snBasic p L).FQ :=
    (permits p).basic_fq (sn_good p) (Tray.Frame.safe_coe _ _)
  change (snBasic p L).cdga.cxHom.arrow.rg.Qiso
  rw [Coeffs.Hom.rg_arrow]
  exact fun i => (h.qiso i.unop).rg

/- The two transported identities use the diagramwise log de Rham
identification, as in Deep/Absolute/ComparisonProof.lean.  To avoid
expanding equality of sections in the ambient large functor categories,
first transport on objects, then compare components by HEq. -/
open Geo
theorem omegaDomain (q : ℕ) [Fact q.Prime] : LogSeries q = (Ωc q).rg :=
  funext fun _ => (Geo.Log_eq _).trans (LogFam.DR_eq (snF q))

/-- The geometric truncation with the source identified by domain equality. -/
abbrev omegaOnLog (q : ℕ) [Fact q.Prime] : (LogSeries q).Map (ΩSeries q) :=
  Eq.mpr (congrArg (fun F : Series.{0} (Sn q) => F.Map (ΩSeries q)) (omegaDomain q)) (snTruncate q)

private theorem omega_cast_heq.{v} {A B : Sort v} (e : A = B) (b : B) : HEq (Eq.mpr e b) b := by
  cases e
  rfl

lemma omegaOnLog_heq (q : ℕ) [Fact q.Prime] : HEq (omegaOnLog q) (snTruncate q) :=
  omega_cast_heq (congrArg (fun F : Series.{0} (Sn q) => F.Map (ΩSeries q)) (omegaDomain q)) (snTruncate q)

private theorem natHEq {J : Type*} [Category* J] {F G F' G' : J ⥤ Cx.{0}}
    {u : Cx.NatX F G} {v : Cx.NatX F' G'} (ef : F = F') (eg : G = G')
    (h : ∀ i, HEq (u.app i) (v.app i)) : HEq u v := by
  cases ef
  cases eg
  exact heq_of_eq (Cx.NatX.ext fun i => eq_of_heq (h i))

private theorem pairHEq {J : Type*} [Category* J] {F G : J ⥤ Cx.{0}}
    {u : Cx.PairingF F F F} {v : Cx.PairingF G G G} (ef : F = G)
    (h : ∀ i, HEq (u.app i) (v.app i)) : HEq u v := by
  cases ef
  exact heq_of_eq (Cx.PairingF.ext (funext fun i => eq_of_heq (h i)))

private lemma dr_heq {J : Type*} [Category* J] {S T : LogSch}
    {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {u : S ⟶ T} (f : LogFam.DMap X Y u) :
    HEq f.dr f.coeffArrow.rg :=
  natHEq (DR_eq Y) (DR_eq X) (fun _ => HEq.rfl)

private lemma cup_heq {J : Type*} [Category* J] {S : LogSch} (X : J ⥤ LogFam S) :
    HEq (LogFam.drCup X) (LogFam.forms X).cup.rg :=
  pairHEq (DR_eq X) (fun _ => HEq.rfl)

private lemma preserves_cast {q : ℕ} [Fact q.Prime]
    {P P' Q : Series.{0} (Sn q)} {a : Actions snBC P} {a' : Actions snBC P'}
    {b : Actions snBC Q} {f : P'.Map Q}
    (e : P = P')
    (hr : ∀ {L K : ℕ} (h : (K : ℕ∞) ≤ L) (g : GQp q), HEq (a.res h g) (a'.res h g))
    (hc : ∀ L, HEq (a.cup L) (a'.cup L))
    (h : Preserves a' b f) :
    Preserves a b (Eq.mpr (congrArg (fun F : Series.{0} (Sn q) => F.Map Q) e) f) := by
  subst P'
  have ea : a = a' := by
    cases a with
    | mk res cup =>
      cases a' with
      | mk res' cup' =>
        have er : @res = @res' := by
          funext L K k g
          exact eq_of_heq (hr k g)
        have ec : cup = cup' := funext fun L => eq_of_heq (hc L)
        cases er
        cases ec
        rfl
  subst a'
  exact h

lemma trunc_preserves (q : ℕ) [Fact q.Prime] :
    Preserves (logAct q) (ωAct q) (omegaOnLog q) := by
  unfold omegaOnLog
  exact preserves_cast (a := logAct q) (a' := (aΩ q).rg) (b := ωAct q)
    (f := snTruncate q) (omegaDomain q)
    (fun _ g => dr_heq (snTwist g)) (fun _ => cup_heq (snF q)) (truncC_maps q).preserves

private lemma cut_transport {J : Type*} [Category* J] {F F' G G' : J ⥤ Cx.{0}} {T : J ⥤ Cx}
    (e : G = G') (ef : F = F') (u : Cx.NatX F G) (v : Cx.NatX F' G')
    (uv : HEq u v) (f : Cx.NatX G' T) (h : f.comp v = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T) e) f).comp u = 0 := by
  cases e
  cases ef
  cases eq_of_heq uv
  exact h

section
open DiffSpace
private abbrev Cells {J : Type*} [Category* J] (S : SheafTheory) (Y : J ⥤ DiffSpace) :=
  Σ D : Coeffs.{0,0} (DiffSpace.sites Y), D.Hom (S.coeffs Y)

private theorem preCut {J : Type*} [Category* J] (S : SheafTheory) (Y : J ⥤ DiffSpace) (p : ℤ) :
    (⟨(S.cut p).sh.coeffs Y, (S.cut p).ι.hom.pre Y⟩ : Cells S Y) =
      ⟨((S.coeffs Y).cut p).cx, ((S.coeffs Y).cut p).ι⟩ := rfl

private theorem evalHom {J : Type*} [Category* J] {T S : SheafTheory}
    (u : T.Hom S) (Y : J ⥤ DiffSpace) :
    HEq (u.hyper.eval Y) (u.hom.pre Y).rg :=
  natHEq (T.hyper_eval Y) (S.hyper_eval Y) (fun _ => HEq.rfl)

private theorem cellEq {J : Type*} [Category* J] {S : SheafTheory} {Y : J ⥤ DiffSpace}
    {a b : Cells S Y} (e : a = b) : HEq a.2.rg b.2.rg := by cases e; rfl

private theorem cutEq {J : Type*} [Category* J] (S : SheafTheory) (Y : J ⥤ DiffSpace) (p : ℤ) :
    HEq ((S.cut p).ι.hyper.eval Y) ((S.coeffs Y).cut p).ι.rg :=
  HEq.trans (evalHom (S.cut p).ι Y) (cellEq (preCut S Y p))

private theorem cutObj {J : Type*} [Category* J] (S : SheafTheory) (Y : J ⥤ DiffSpace) (p : ℤ) :
    (S.cut p).sh.hyper.eval Y = ((S.coeffs Y).cut p).cx.Rsections :=
  ((S.cut p).sh.hyper_eval Y).trans
    (congrArg (fun d : Cells S Y => d.1.Rsections) (preCut S Y p))

private lemma cut_zero_hyper {J : Type*} [Category* J]
    (S : DiffSpace.SheafTheory) (X : J ⥤ DiffSpace) {T : Jᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (S.coeffs X).Rsections T)
    (h : f.comp ((S.coeffs X).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T) (S.hyper_eval X)) f).comp
      ((S.cut d).ι.hyper.eval X) = 0 :=
  cut_transport (S.hyper_eval X) (cutObj S X d)
    ((S.cut d).ι.hyper.eval X) ((S.coeffs X).cut d).ι.rg (cutEq S X d) f h

end

private lemma cut_zero_logFamily {J : Type*} [Category* J] {S : LogSch}
    (X : J ⥤ LogFam S) {T : Jᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (coeffs X).Rsections T)
    (h : f.comp ((coeffs X).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T) (DR_eq X)) f).comp
      (drInc X d) = 0 :=
  cut_zero_hyper DiffSpace.deRham (spaces X) d f h

private lemma cut_zero_log {K : Type} [CommRing K]
    {T : (SNC K)ᵒᵖ ⥤ Cx} (d : ℤ)
    (f : Cx.NatX (coeffs (SnPair.log (Sp K))).Rsections T)
    (h : f.comp ((coeffs (SnPair.log (Sp K))).cut d).ι.rg = 0) :
    (Eq.mpr (congrArg (fun R => Cx.NatX R T)
      ((Log_eq K).trans (DR_eq (SnPair.log (Sp K))))) f).comp
      (Loginc K d) = 0 :=
  cut_zero_logFamily (SnPair.log (Sp K)) d f h

private lemma cut_rg_zero {J : Type*} [Category* J] {S : Sites J}
    (T : TrayCoeffs S) (L : ℕ) :
    ((T.toTrunc L).cdga.cxHom.arrow.rg).comp ((T.cdga.cx.cut L).ι.rg) = 0 := by
  rw [Coeffs.Hom.rg_arrow, ← Coeffs.Hom.rg_comp, TrayCoeffs.toTrunc_cut, Coeffs.Hom.rg_zero]

private lemma map_cast_apply {J : Type*} [Category* J] {P P' Q : Series.{0} J}
    (e : P = P') (f : P'.Map Q) (L : ℕ) :
    (Eq.mpr (congrArg (fun F : Series.{0} J => F.Map Q) e) f) L =
      Eq.mpr (congrArg (fun R => Cx.NatX R (Q L)) (congrFun e L)) (f L) := by
  subst P'
  rfl

lemma snTruncate_zero (p : ℕ) [Fact p.Prime] (L : ℕ) :
    (omegaOnLog p L).comp (Loginc (Qpbar p) L) = 0 := by
  change ((Eq.mpr (congrArg (fun F : Series.{0} (Sn p) => F.Map (ΩSeries p))
    (omegaDomain p)) (snTruncate p)) L).comp (Loginc (Qpbar p) L) = 0
  rw [map_cast_apply (omegaDomain p) (snTruncate p) L]
  exact cut_zero_log L (snTruncate p L) (cut_rg_zero (snOmega p) L)

end OAI.NumberTheory.Transcendence.Deep.Period
