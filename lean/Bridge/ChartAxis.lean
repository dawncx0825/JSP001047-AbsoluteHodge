module
public import Bridge.ChartTrace
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Point.AChart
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
variable {D J : Y.X.IdealSheafData} {g b : Y.X.Raw} {E : (Y.prod (Params Unit ℂ)).X.IdealSheafData}
    (st : ∀ z, D.stalk z = Ideal.span {b z})
    (sg : ∀ z, J.stalk z = Ideal.span {g z})
    (e : ∀ z, E.stalk z = Ideal.span {linear Y g b z})
local notation "P₁" => SFT.closedSub (R₁) E
local notation "i₁" => SFT.closedImm (R₁) E
local notation "p₁" => (i₁) ≫ SFT.fst Y (A₁)
local notation "D₁" => Scheme.IdealSheafData.comap D (SFT.Hom.hom (p₁))
local notation "d₂" => SFT.closedImm Y D
local notation "J₁" => Scheme.IdealSheafData.comap J (SFT.Hom.hom (d₂))
local notation "i₂" => SFT.closedImm (P₁) (D₁)
local notation "j₂" => SFT.closedImm (SFT.closedSub Y D) (J₁)
local notation "s₀" => Sp.pt (RingHom.id ℂ)


include st in
theorem open_ratio {L : Y.X.Line} (hg : L.Reg g) (hb : L.Reg b) :
    ∃ u : C((Y.openSub D.support.compl).ratPt,ℂ),
    ∀ (x : (Y.openSub D.support.compl).ratPt) (t : ℂ),
      let y := ((Y.openImm D.support.compl).pt x).val
      y.eval g + t * y.eval b = 0 ↔ t = u x := by
  let U := Y.openSub D.support.compl
  let i := Y.openImm D.support.compl
  have hu (x : U.X) : IsUnit (b (i.hom x)) := by
    by_contra n
    have h : i.hom x ∈ D.support := by
      rw [mem_support_iff_stalk_ne_top,st,ne_eq,Ideal.span_singleton_eq_top];exact n
    exact x.property h
  let r := i.hom.rawMap (g * Y.X.rinv b)
  have hr : U.X.RegOn univ r := fun x _ =>
    ((hg _).mul_rinv (hb _) (hu x)).map i.hom x
  have c : Continuous (fun x : U.ratPt => x.val.eval r) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (Scheme.pt.continuousAt_eval (hr _ trivial)).comp continuousAt_subtype_val
  refine ⟨⟨_,c.neg⟩,fun x t => ?_⟩
  let y := i.hom.pt x.val
  have ne : y.eval b ≠ 0 := (off_mem D st (i.pt x)).mp ⟨x,rfl⟩
  change y.eval g + t * y.eval b = 0 ↔ t = -x.val.eval r
  have eq : x.val.eval r = y.eval g / y.eval b := by
    unfold r y
    rw [← Scheme.pt.eval_pt,map_mul,Scheme.pt.eval_rinv,div_eq_mul_inv]
  rw [eq,← neg_div,eq_div_iff ne,add_comm,add_eq_zero_iff_eq_neg]

#print axioms open_ratio
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
