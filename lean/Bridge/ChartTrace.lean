module
public import Bridge.ChartSquare
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Scheme.IdealSheafData IsLocalRing
set_option maxHeartbeats 1400000
local notation "A₁" => Params Unit ℂ
local notation "R₁" => SFT.prod Y (A₁)
local notation "f₁" => SFT.Hom.hom (SFT.fst Y (A₁))
local notation "t₁" => Scheme.Hom.rawMap (SFT.Hom.hom (SFT.snd Y (A₁))) (Params.x ℂ ())

set_option backward.isDefEq.respectTransparency false

def axis (Y : SchFT ℂ) : (Y.prod (Params Unit ℂ)).ratPt ≃ₜ Y.ratPt × ℂ :=
  (pair Y Unit).symm.trans ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique Unit ℂ))

theorem axis_first (x : (R₁).ratPt) :
    (axis Y x).1 = (Y.fst (A₁)).pt x := by
  obtain ⟨⟨y,v⟩,rfl⟩ := (pair Y Unit).surjective x
  rw [axis,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  exact Subtype.ext (pair_fst y v).symm

theorem axis_eval (x : (R₁).ratPt) :
    (axis Y x).2 = x.val.eval (t₁) := by
  obtain ⟨⟨y,v⟩,rfl⟩ := (pair Y Unit).surjective x
  rw [axis,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,← Scheme.pt.eval_pt]
  exact (by
    rw [show (Y.snd (A₁)).hom.pt (pair Y Unit (y,v)).val = _ from pair_snd y v]
    rw [Params.eval_x,Params.coord_mkPt]
    rfl)

theorem axis_linear (x : (R₁).ratPt) (g b : Y.X.Raw) :
    x.val.eval (linear Y g b) =
      (axis Y x).1.val.eval g + (axis Y x).2 * (axis Y x).1.val.eval b := by
  rw [axis_first,axis_eval,linear,map_add,map_mul,← Scheme.pt.eval_pt _ _ g,← Scheme.pt.eval_pt _ _ b]
  rfl

theorem axis_mem (E : (R₁).X.IdealSheafData) {g b : Y.X.Raw}
    (e : ∀ z, E.stalk z = Ideal.span {linear Y g b z}) (q : Y.ratPt × ℂ) :
    q ∈ range (axis Y ∘ ((R₁).closedImm E).pt) ↔
        q.1.val.eval g + q.2 * q.1.val.eval b = 0 := by
  obtain ⟨x,rfl⟩ := (axis Y).surjective q
  rw [range_comp,(axis Y).injective.mem_set_image,cut_mem E e,axis_linear]

#print axioms axis_mem
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
