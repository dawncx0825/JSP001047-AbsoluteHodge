module
public import Bridge.QPSite
public import Bridge.EtaleCell

/-! Restrict the geometric étale-to-analytic comparison to the smooth
quasi-projective site. Pulling back along the natural homeomorphism
retains the unit and the comparison on the original projective object. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.EtaleArch
open CategoryTheory AlgebraicGeometry Opposite
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate (QP)
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] (σ : k →+* ℂ) (A : Type) [AddCommGroup A]

abbrev source (k : Type) [Field k] (A : Type) [AddCommGroup A] :=
  Et.via (qpToSFT k ⋙ SFT.forget _) A

abbrev target := (QP.ptFunctor σ).op ⋙ Betti.sheafTheory A

/-- Both realizations use the same étale complex for every embedding. -/
def comparison : Cx.NatX (source k A) (target σ A) :=
  (Cx.NatX.ofNatTrans (Functor.whiskerRight (NatTrans.op (asSFTPtIso σ).hom)
    (Betti.sheafTheory A))).comp ((Arch.cmp (Sp.pt σ) A).whisker (qpToSFT k).op)

def homeoMap (X : QP k) : C(X.pt σ, (asSFT X).pt (Sp.pt σ)) :=
  ⟨asSFTHomeo X σ, (asSFTHomeo X σ).continuous⟩

theorem comparison_app (X : QP k) :
    (comparison σ A).app (op X) =
      (Betti.sheafPull A (homeoMap σ X)).comp (Arch.relCompare (asSFT X).π (Sp.pt σ) A) := rfl

theorem comparison_unit [EtaleAnFacts] (X : QP k) :
    ((comparison σ A).app (op X)).comp (Et.augMap (asSFT X).X A) =
      Betti.coeffUnit (TopSite (X.pt σ)) (Cx.single 0 A) := by
  erw [comparison_app, Cx.Hom.comp_assoc, Arch.relCompare_unit]
  exact (Betti.coeffUnit_nat _ (.id (Cx.single 0 A))).trans (Cx.Hom.comp_id _)

universe u

theorem qiso_iso {U V : Cx.{u}} (e : U ≅ V) : e.hom.Qiso := by
  apply Cx.Hom.qiso_of_bijective
  intro i
  have l : Function.LeftInverse (e.inv.f i) (e.hom.f i) :=
    fun x => congrArg (fun a : U ⟶ U => a.f i x) e.hom_inv_id
  have r : Function.RightInverse (e.inv.f i) (e.hom.f i) :=
    fun x => congrArg (fun a : V ⟶ V => a.f i x) e.inv_hom_id
  exact ⟨l.injective, r.surjective⟩

theorem homeoMap_qiso (X : QP k) : (Betti.sheafPull A (homeoMap σ X)).Qiso :=
  qiso_iso ((Betti.sheafTheory A).mapIso ((asSFTPtIso σ).app X).op)

theorem comparison_qiso [IsAlgClosed k] [ArtinComparison] (n : ℕ) [NeZero n] :
    (comparison σ (ZMod n)).Qiso :=
  fun X => (homeoMap_qiso σ (ZMod n) X.unop).comp
    (ArtinComparison.qiso (asSFT X.unop) (Sp.pt σ) n)

/-- The maps commute with coefficient reduction, including the whole tower
of finite quotients. -/
theorem comparison_post {B : Type} [AddCommGroup B] (a : A →+ B) :
    (comparison σ B).comp (Et.viaPost (qpToSFT k ⋙ SFT.forget _) a) =
      ((Betti.theoryPost a).whisker (QP.ptFunctor σ).op).comp (comparison σ A) := by
  apply Cx.NatX.ext
  intro X
  let U := X.unop
  have h := Arch.relCompare_post (asSFT U).π (Sp.pt σ) a
  have h' := (Betti.theoryPost a).naturality (TopCat.ofHom (homeoMap σ U)).op
  exact (congrArg (Betti.sheafPull B (homeoMap σ U)).comp h).trans
    (congrArg (fun v => v.comp (Arch.relCompare (asSFT U).π (Sp.pt σ) A)) h')

theorem pull_comp {U V W : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] (u : C(U,V)) (v : C(V,W)) :
    (Betti.sheafPull A u).comp (Betti.sheafPull A v) = Betti.sheafPull A (v.comp u) :=
  ((Betti.sheafTheory A).map_comp (TopCat.ofHom v).op (TopCat.ofHom u).op).symm

section Recover
variable (X : SchFT k) (hs : Smooth X.π) (hp : IsProjective X.π)
local notation "Z" => asQP X hs hp

/-- Étale pullback from the original scheme to its functor-of-points model. -/
def recover : (Et.cochain A X.X).Hom (Et.cochain A (asSFT (Z)).X) :=
  Et.pull A (asSFTRecover X hs hp).hom.hom

theorem recover_qiso : (recover A X hs hp).Qiso :=
  qiso_iso ((Et.via (SFT.forget (Sp k)) A).mapIso (asSFTRecover X hs hp).op)

def recoverMap : C((asSFT (Z)).pt (Sp.pt σ), X.pt (Sp.pt σ)) :=
  ((SFT.anFunctor (Sp.pt σ)).map (asSFTRecover X hs hp).hom).hom

theorem recoverMap_eq :
    (recoverMap σ X hs hp).comp (homeoMap σ (Z)) =
      (⟨asQPHomeo X hs hp σ, (asQPHomeo X hs hp σ).continuous⟩ : C((Z).pt σ, X.pt (Sp.pt σ))) :=
  ContinuousMap.ext (asSFTRecover_homeo σ X hs hp)

theorem comparison_recover (B : Type) [CommRing B] :
    ((comparison σ B).app (op (Z))).comp (recover B X hs hp) = etaleMap X hs hp σ B := by
  have h : (Arch.relCompare (asSFT (Z)).π (Sp.pt σ) B).comp (recover B X hs hp) =
      (Betti.sheafPull B (recoverMap σ X hs hp)).comp (Arch.relCompare X.π (Sp.pt σ) B) :=
    Arch.relCompare_pull _ _ _ _ B (asSFTRecover X hs hp).hom.hom (recoverMap σ X hs hp) (fun _ => rfl)
  have hpull := (pull_comp B (homeoMap σ (Z)) (recoverMap σ X hs hp)).trans
    (congrArg (Betti.sheafPull B) (recoverMap_eq σ X hs hp))
  exact (congrArg (Betti.sheafPull B (homeoMap σ (Z))).comp h).trans
    (congrArg (fun a => a.comp (Arch.relCompare X.π (Sp.pt σ) B)) hpull)

theorem comparison_recover_H (B : Type) [CommRing B] (i : ℤ)
    (z : (Et.cochain B X.X).H i) :
    ((comparison σ B).app (op (Z))).H i ((recover B X hs hp).H i z) =
      (etaleMap X hs hp σ B).H i z := by
  rw [← comparison_recover σ X hs hp B]
  exact DFunLike.congr_fun (Cx.Hom.comp_H ((comparison σ B).app (op (Z)))
    (recover B X hs hp) i).symm z

end Recover
end AbsoluteHodge.Bridge.EtaleArch
