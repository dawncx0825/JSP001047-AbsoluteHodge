module
public import Bridge.EtaleModel
public import Bridge.EtaleFlightCommon
public import Bridge.EtaleUnit

/-! A comparison through the same étale diagram over both embeddings. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.EtaleArch.Model
open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Cubical EtaleFlight

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n]
    (M : Model k n) (σ τ : k →+* ℂ)
local notation "A" => ZMod n
local instance artin : ArtinKit := ArtinKit.assembled

def cospan : Comparison A σ (totalTheory M.G) where
  target := totalTheory (middleQP A σ)
  nonneg := middleQP_ge A σ
  sing := toMiddleTheory A σ
  source := totalTheoryMap ((fromConstantQP A σ).comp ((comparison σ A).comp M.u))
  sing_qi := toMiddleTheory_qi A σ
  source_qi X := (totalTheoryMap_qiso_iff _ X).mpr
    ((fromConstantQP_qiso A σ X).comp ((comparison_qiso σ n (op X)).comp (M.qi (op X))))

theorem match_slice (X : QP k) (i : ℤ) (x : (X.B σ A).slice i) (z : (M.G.obj (op X)).H i)
    (h : Cubical.equiv (X.pt σ) A i x =
      ((comparison σ A).app (op X)).H i ((M.u.app (op X)).H i z)) :
    (M.cospan σ).matchesClass X x.val (totalEquiv _ i z).val := by
  let f := (fromConstantQP A σ).app (op X)
  let g := (comparison σ A).app (op X)
  let u := M.u.app (op X)
  have hx : Cubical.equiv (X.pt σ) A i x = (g.comp u).H i z :=
    h.trans (DFunLike.congr_fun (Cx.Hom.comp_H g u i).symm z)
  have he : (totalMap f).Hi i (totalEquiv _ i (Cubical.equiv (X.pt σ) A i x)) =
      (totalMap (f.comp (g.comp u))).Hi i (totalEquiv _ i z) := by
    refine (total_natural f i _).symm.trans ?_
    refine Eq.trans ?_ (total_natural (f.comp (g.comp u)) i z)
    exact congrArg (totalEquiv _ i) ((congrArg (f.H i) hx).trans
      (DFunLike.congr_fun (Cx.Hom.comp_H f (g.comp u) i).symm z))
  exact congrArg Subtype.val ((toMiddleTheory_Hi A σ X i x).trans he)

theorem match_unit (X : QP k) (a : A) (z : (M.G.obj (op X)).H 0)
    (hz : (M.u.app (op X)).H 0 z =
      (Et.augMap (asSFT X).X A).H 0 ((Cx.single.HEquiv 0 A).symm a)) :
    (M.cospan σ).matchesClass X (Sing.bCnst (X.pt σ) A a) (totalEquiv _ 0 z).val := by
  obtain ⟨x,hx,he⟩ := equiv_cnst (X.pt σ) A a
  rw [← hx]
  apply M.match_slice σ X 0 x z
  refine he.trans ?_
  let g := (comparison σ A).app (op X)
  let u := Et.augMap (asSFT X).X A
  have e := congrArg (fun f => Cx.Hom.H f 0 ((Cx.single.HEquiv 0 A).symm a))
    (comparison_unit σ A X).symm
  exact e.trans ((DFunLike.congr_fun (Cx.Hom.comp_H g u 0) _).trans (congrArg (g.H 0) hz.symm))

theorem units (X : QP k) (a : A) :
    common (M.cospan σ).matchesClass (M.cospan τ).matchesClass X
      (Sing.bCnst (X.pt σ) A a) (Sing.bCnst (X.pt τ) A a) := by
  obtain ⟨z,hz⟩ := (M.qi (op X) 0).surjective
    ((Et.augMap (asSFT X).X A).H 0 ((Cx.single.HEquiv 0 A).symm a))
  exact ⟨_, M.match_unit σ X a z hz, M.match_unit τ X a z hz⟩

end AbsoluteHodge.Bridge.EtaleArch.Model
