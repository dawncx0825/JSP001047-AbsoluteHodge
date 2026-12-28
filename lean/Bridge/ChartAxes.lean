module
public import Bridge.ChartTrace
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



theorem lifted_pair {A B C D E : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace E]
    (g b : A → ℂ) (p : B → A × ℂ) (i : D → A) (j : C → D) (k : E → B)
    (ep : IsEmbedding p) (ei : IsEmbedding i) (ej : IsEmbedding j) (ek : IsEmbedding k)
    (hp : ∀ x, x ∈ range p ↔ g x.1 + x.2 * b x.1 = 0)
    (hi : ∀ x, x ∈ range i ↔ b x = 0)
    (hj : ∀ x, x ∈ range j ↔ g (i x) = 0)
    (hk : ∀ x, x ∈ range k ↔ b (p x).1 = 0) :
    ∃ u : E ≃ₜ C × ℂ, ∀ x, (p (k x)).1 = i (j (u x).1) := by
  let w : C × ℂ → A × ℂ := Prod.map (i ∘ j) id
  have ew : IsEmbedding w := (ei.comp ej).prodMap (Homeomorph.refl ℂ).isEmbedding
  have hw (x : A × ℂ) : x ∈ range w ↔ b x.1 = 0 ∧ g x.1 = 0 := by
    constructor
    · rintro ⟨⟨y,t⟩,rfl⟩
      exact ⟨(hi _).mp ⟨j y,rfl⟩,(hj (j y)).mp ⟨y,rfl⟩⟩
    · rintro ⟨h,r⟩
      obtain ⟨y,hy⟩ := (hi _).mpr h
      obtain ⟨a,ha⟩ := (hj y).mpr (by rw [hy];exact r)
      exact ⟨(a,x.2),Prod.ext ((congrArg i ha).trans hy) rfl⟩
  have im : range (p ∘ k) = range w := by
    ext x
    rw [hw]
    constructor
    · rintro ⟨a,rfl⟩
      have hb := (hk (k a)).mp ⟨a,rfl⟩
      have h := (hp (p (k a))).mp ⟨k a,rfl⟩
      rw [hb,mul_zero,add_zero] at h
      exact ⟨hb,h⟩
    · rintro ⟨hb,hg⟩
      obtain ⟨a,rfl⟩ := (hp x).mpr (by rw [hb,hg];ring)
      obtain ⟨z,rfl⟩ := (hk a).mpr hb
      exact ⟨z,rfl⟩
  obtain ⟨v,hv⟩ := compareImage (ep.comp ek) ew im
  exact ⟨v,fun x => congrArg Prod.fst (hv x)⟩

include st sg e in
theorem base_locus :
    ∃ u : ((P₁).closedSub (D₁)).ratPt ≃ₜ
      ((Y.closedSub D).closedSub (J₁)).ratPt × ℂ,
      ∀ x, ((p₁).closedSub (D₁) D le_rfl).pt x = (j₂).pt (u x).1 := by
  let f : (P₁).ratPt → Y.ratPt × ℂ := axis Y ∘ (i₁).pt
  have ef : IsEmbedding f := (axis Y).isEmbedding.comp ((i₁).isEmbedding_pt _)
  have eq (a : (P₁).ratPt) : (f a).1 = (p₁).pt a := axis_first _
  have on (x : (P₁).ratPt) : x ∈ range (i₂).pt ↔ (f x).1.val.eval b = 0 := by
    rw [cut_mem _ (stalk_section (p₁).hom st),eq,← Scheme.pt.eval_pt]; rfl
  have right (y : (Y.closedSub D).ratPt) : y ∈ range (j₂).pt ↔
      ((d₂).pt y).val.eval g = 0 := by
    rw [cut_mem _ (stalk_section (d₂).hom sg),← Scheme.pt.eval_pt]; rfl
  obtain ⟨v,hv⟩ := lifted_pair (A := Y.ratPt) (fun x => x.val.eval g) (fun x => x.val.eval b) f
    (d₂).pt (j₂).pt (i₂).pt ef ((d₂).isEmbedding_pt _) ((j₂).isEmbedding_pt _)
    ((i₂).isEmbedding_pt _) (axis_mem E e) (cut_mem D st) right on
  refine ⟨v,fun x => ((d₂).isEmbedding_pt _).injective ?_⟩
  have t := (eq ((i₂).pt x)).symm.trans (hv x)
  have q := (p₁).closedSub_imm (D₁) D le_rfl
  exact (congrArg (fun i => SFT.Hom.pt i x) q).trans t

#print axioms base_locus
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
