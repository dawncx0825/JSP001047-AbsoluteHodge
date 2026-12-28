module
public import Bridge.ChartPair
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open LineBundle Disk.Arc
variable {K : Type} [CommRing K] {X : SchFT K} {L : X.X.Line}

open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies IteratedPeriods
set_option maxHeartbeats 1400000
variable {W : Hall} {M : AffineCompactification W.A}
    {L : (ambient M).X.Line} {d : Option ι → (ambient M).X.Raw}
local notation "X₁" => ambient M
local notation "c₁" => SFT.cart (X₁) (Sp.map W.a.toRingHom)
local notation "Z₁" => SFT.baseChange (X₁) (Sp.map W.a.toRingHom)
local notation "d₁" => fun i => Scheme.Hom.rawMap (SFT.Cart.hom (c₁)) (d i)

local notation "R₀" => MvPolynomial (Option ι) ℂ
local notation "a₀" => (MvPolynomial.C : ℂ →+* R₀)
local notation "D₀" => SFT.baseChange (Z₁) (Sp.map a₀)
local notation "P₀" => SFT.Cart.hom (SFT.cart (Z₁) (Sp.map a₀))
local notation "τ₀" => Sp.pt (RingHom.id ℂ)
local notation "T₁" => cone W M d

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

def point (x : T₁) : (D₀).X.pt ℂ :=
  (pair (Z₁) (Option ι) (liftAmbient W M x.val.1,component x.val.2)).val

theorem point_embedding :
    IsEmbedding (point (W := W) (M := M) (d := d)) := by
  exact IsEmbedding.subtypeVal.comp ((pair (Z₁) (Option ι)).isEmbedding.comp
    (((liftAmbient W M).isEmbedding.prodMap emb_component).comp IsEmbedding.subtypeVal))

theorem point_eval (x : (X₁).pt (W.seat W.a)) (v : Space ι) :
    (pair (Z₁) (Option ι) (liftAmbient W M x,component v)).val.eval (total (Z₁) (d₁)) =
      sectionValue (W := W) (X₁) d v x.val := by
  refine (pair_eval (d₁) (liftAmbient W M x) (component v)).trans ?_
  apply Finset.sum_congr rfl
  exact fun i _ => congrArg (component v i * ·) (eval_base x (d i))

theorem cover {T : Scheme.{0}} {i : T ⟶ (D₀).X} (hi : i.IsHypersurface (total (Z₁) (d₁))) :
    ∃ f : T₁ → T.pt ℂ, (∀ x, i.pt (f x) = point x) ∧ IsEmbedding f ∧
      (∀ x, (i ≫ (D₀).π).pt (f x) = (Params.mkPt (τ₀) (component x.val.2)).val) ∧
      ∀ (y : T.pt ℂ) (v : Space ι),
        (i ≫ (D₀).π).pt y = (Params.mkPt (τ₀) (component v)).val →
        ∃ x, f x = y ∧ x.val.2 = v := by
  have := hi.closed
  have h (x : T₁) : point x ∈ range (i.pt : T.pt ℂ → _) :=
    (hi.mem_range_pt_iff _).mpr ((point_eval (d := d) x.val.1 x.val.2).trans x.property)
  choose f hf using h
  have e : i.pt ∘ f = point := funext hf
  have ef : IsEmbedding (i.pt ∘ f) := e.symm ▸ point_embedding
  refine ⟨f,hf,IsEmbedding.of_comp (i.isEmbedding_pt.continuous_iff.mpr ef.continuous)
    i.continuous_pt ef,?_,?_⟩
  · intro x
    rw [Scheme.pt.pt_comp,hf]
    exact pair_snd _ _
  · intro y v hy
    obtain ⟨z,eq⟩ := solve_pair (Y := Z₁) (i.pt y) (component v) hy
    obtain ⟨w,rfl⟩ := (liftAmbient W M).surjective z
    have hw : sectionValue (W := W) (X₁) d v w.val = 0 :=
      (point_eval (W := W) (M := M) (d := d) w v).symm.trans
        ((congrArg (fun a : (D₀).X.pt ℂ => a.eval (total (Z₁) (d₁))) eq).trans (hi.eval_zero y))
    exact ⟨⟨(w,v),hw⟩,i.isEmbedding_pt.injective ((hf _).trans eq),rfl⟩

#print axioms cover
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
