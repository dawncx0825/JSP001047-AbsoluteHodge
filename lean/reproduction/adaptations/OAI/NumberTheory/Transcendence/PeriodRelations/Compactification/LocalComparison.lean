module
public import OAI.NumberTheory.Transcendence.Geo.Deligne.LerayTest
import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact
@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Compactification

open Deligne Function
attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Arrow.rg CxSh.Hom.rg Geom.pushCx

private def toTest {J : Type*} [Category* J] {X : J ⥤ Cx.{0}}
    (d : Σ Y : WDiag J, Cx.NatX X Y.tot) : FilTest X where
  target := d.1.tot
  level := d.1.dec.W
  via := d.2
  inc := d.1.dec.inc

private lemma pre_toTest {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {X : J ⥤ Cx.{0}} (Y : WDiag J) (v : Cx.NatX X Y.tot) :
    (toTest ⟨Y,v⟩).pre F = toTest ⟨Y.pre F, v.whisker F⟩ :=
  rfl

private lemma diag_ext {I : Type*} [Category* I] {X Y : WDiag I}
    (ho : ∀ i, X.obj i = Y.obj i) (ht : X.tot = Y.tot) : X = Y := by
  suffices h : WDiag.pack.obj X = WDiag.pack.obj Y from
    congrArg WDiag.unpack.obj h
  refine CategoryTheory.Functor.ext ho ?_
  intro i j f
  let : WObj.totF.Faithful := ⟨fun h => WObj.Hom.ext h⟩
  apply WObj.totF.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom ht f

private lemma pre_obj {I J : Type*} [Category* I] [Category* J]
    (F : I ⥤ J) (X : WDiag J) (i) :
    (X.pre F).obj i = X.obj (F.obj i) := rfl

private lemma pre_rg {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S : Sites.{0} J} (X : Coeffs.{0,0} S) :
    F.op ⋙ X.Rsections = (X.pre F).Rsections := rfl

private lemma pre_Rpush {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S T : Sites.{0} J} (f : S.Map T) (X : Coeffs.{0,0} S) :
    (f.Rpush X).pre F = (f.pre F).Rpush (X.pre F) := rfl

private lemma leray_app {J : Type*} [Category* J] {S T : Sites.{0} J}
    (f : S.Map T) (X : Coeffs.{0,0} S) (i) :
    (f.leray X).app i ≍ (f.app i.unop).leray (X.obj i.unop) := by rfl

private lemma sig_ext {J : Type*} [Category* J] {X : J ⥤ Cx}
    (Y Z : WDiag J) (u : Cx.NatX X Y.tot) (v : Cx.NatX X Z.tot)
    (ho : ∀ i, Y.obj i = Z.obj i) (ht : Y.tot = Z.tot)
    (hv : ∀ i, u.app i ≍ v.app i) :
    (⟨Y,u⟩ : Σ Y : WDiag J, Cx.NatX X Y.tot) = ⟨Z,v⟩ := by
  obtain rfl := diag_ext ho ht
  exact Sigma.ext rfl (heq_of_eq (Cx.NatX.ext fun i => eq_of_heq (hv i)))

private lemma wtest_rep {J : Type*} [Category* J]
    {S T : Sites.{0} J} (f : S.Map T) (X : Coeffs.{0,0} S) :
    f.weightTest X = toTest ⟨f.weights X, f.leray X⟩ := rfl

private lemma weight_cpx {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S T : Sites.{0} J} (f : S.Map T) (X : Coeffs.{0,0} S) :
    ((f.weights X).pre F.op).tot = ((f.pre F).weights (X.pre F)).tot := by
  change F.op ⋙ (f.Rpush X).Rsections = ((f.pre F).Rpush (X.pre F)).Rsections
  rw [pre_rg, pre_Rpush]

private lemma pull_vertex {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {T : Sites.{0} J} (A : Coeffs.{0,0} T) (i) :
    ((Coeffs.Rfil (Coeffs.WFil.trunc A)).pre F.op).obj i =
      (Coeffs.Rfil (Coeffs.WFil.trunc (A.pre F))).obj i :=
  (pre_obj F.op _ i).trans ((Coeffs.Rfil_obj (Coeffs.WFil.trunc A) (F.op.obj i)).trans
    (Coeffs.Rfil_obj (Coeffs.WFil.trunc (A.pre F)) i).symm)

private lemma weight_vertex {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S T : Sites.{0} J} (f : S.Map T) (X : Coeffs.{0,0} S) (i) :
    ((f.weights X).pre F.op).obj i = ((f.pre F).weights (X.pre F)).obj i := by
  change ((Coeffs.Rfil (Coeffs.WFil.trunc (f.Rpush X))).pre F.op).obj i =
      (Coeffs.Rfil (Coeffs.WFil.trunc ((f.pre F).Rpush (X.pre F)))).obj i
  rw [← pre_Rpush]
  exact pull_vertex F (f.Rpush X) i

private lemma weight_sections {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S T : Sites.{0} J} (f : S.Map T) (X : Coeffs.{0,0} S) (i) :
    ((f.leray X).whisker F.op).app i ≍ ((f.pre F).leray (X.pre F)).app i :=
  (leray_app f X (F.op.obj i)).trans (leray_app (f.pre F) (X.pre F) i).symm

lemma pre_weightTest {I J : Type*} [Category* I] [Category* J] (F : I ⥤ J)
    {S T : Sites.{0} J} (f : S.Map T) (X : Coeffs.{0,0} S) :
    (f.weightTest X).pre F.op = (f.pre F).weightTest (X.pre F) := by
  rw [wtest_rep, wtest_rep, pre_toTest]
  exact congrArg toTest (sig_ext _ _ _ _ (weight_vertex F f X)
    (weight_cpx F f X) (weight_sections F f X))
end OAI.NumberTheory.Transcendence.PeriodRelations.Compactification
