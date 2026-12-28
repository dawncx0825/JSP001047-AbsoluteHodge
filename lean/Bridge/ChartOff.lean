module
public import Bridge.ChartAxis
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


include st e in
theorem off_axis {L : Y.X.Line} (hg : L.Reg g) (hb : L.Reg b) :
    IsHomeomorph (((p₁).openSub _ D.support.compl le_rfl).an (s₀)) := by
  let i := Y.openImm D.support.compl
  let j := (P₁).openImm ((p₁).hom ⁻¹ᵁ D.support.compl)
  let q := (p₁).openSub _ D.support.compl le_rfl
  let f : (P₁).ratPt → Y.ratPt × ℂ := axis Y ∘ (i₁).pt
  have ef : IsEmbedding f := (axis Y).isEmbedding.comp ((i₁).isEmbedding_pt _)
  obtain ⟨u,hu⟩ := open_ratio st hg hb
  let k : (Y.openSub D.support.compl).ratPt → Y.ratPt × ℂ := fun y => (i.pt y,u y)
  have ck : Continuous k := (i.continuous_pt _).prodMk u.continuous
  have eq (a : (P₁).ratPt) : (f a).1 = (p₁).pt a := axis_first _
  have z (a : (P₁).ratPt) := (axis_mem E e (f a)).mp ⟨a,rfl⟩
  have comm (a) : i.pt (q.pt a) = (f (j.pt a)).1 := by
    rw [eq]
    exact congrArg (fun l => SFT.Hom.pt l a) ((p₁).openSub_imm _ _ le_rfl)
  have he : k ∘ q.an (s₀) = f ∘ j.pt := by
    funext a
    refine Prod.ext (comm a) ?_
    exact ((hu (q.pt a) (f (j.pt a)).2).mp (by rw [comm];exact z _)).symm
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨IsEmbedding.of_comp (q.an _).continuous ck
    (by rw [he];exact ef.comp (j.isEmbedding_pt _)),?_⟩
  intro y
  obtain ⟨a,ha⟩ := (axis_mem E e (k y)).mpr ((hu y (u y)).mpr rfl)
  change f a = k y at ha
  have h : (p₁).pt a = i.pt y := (eq a).symm.trans (congrArg Prod.fst ha)
  have ma : a ∈ range j.pt := by
    rw [SFT.Hom.mem_range_analytic_pt]
    exact ⟨⟨_,show (p₁).hom a.val.support ∈ D.support.compl by
      rw [← support_pt];exact (show ((p₁).pt a).val.support ∈ D.support.compl by
        rw [h];exact y.val.support.property)⟩,rfl⟩
  obtain ⟨b,rfl⟩ := ma
  exact ⟨b,(i.isEmbedding_pt _).injective ((comm b).trans (congrArg Prod.fst ha))⟩

#print axioms off_axis
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
