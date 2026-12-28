module
public import Bridge.ChartEmbed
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


include st sg in
theorem slab {m : ℕ} [IsProper Y.π] (dim : ∀ y, Y.π.rdim y = m+1)
    (sn : Y.π.SNC (two D J)) {L : Y.X.Line} (amp : L.IsVeryAmple Y.π)
    (hg : L.Reg g) (hb : L.Reg b) :
    ∃ (T : Type) (_ : TopologicalSpace T) (f : C(T,Y.ratPt × ℂ)),
      IsEmbedding f ∧
      (∀ q, q ∈ range f ↔ q.1.val.eval g + q.2 * q.1.val.eval b = 0) ∧
      Function.Surjective (pullH ℚ (⟨fun z => (f z).1,f.continuous.fst⟩ : C(T,Y.ratPt)) (m:ℤ)) := by
  obtain ⟨F,hF⟩ := exists_ideal_line (linear_reg hg hb)
  let j := (R₁).closedImm F
  let f : C(((R₁).closedSub F).ratPt,Y.ratPt × ℂ) :=
    ⟨axis Y ∘ j.pt, (axis Y).continuous.comp (j.continuous_pt _)⟩
  have eq : (⟨fun z => (f z).1,f.continuous.fst⟩ : C(((R₁).closedSub F).ratPt,Y.ratPt)) = (j ≫ Y.fst (A₁)).an (s₀) :=
    ContinuousMap.ext fun a => axis_first (j.pt a)
  exact ⟨((R₁).closedSub F).ratPt,inferInstance,f,(axis Y).isEmbedding.comp (j.isEmbedding_pt _),axis_mem F hF,
    by rw [eq]; exact total_onto st sg hF dim sn amp hg hb⟩

#print axioms slab
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
