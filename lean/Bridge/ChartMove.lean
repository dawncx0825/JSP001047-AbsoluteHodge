module
public import Bridge.ChartCover
public import OAI.NumberTheory.Transcendence.Lefschetz.AnalyticMoves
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

theorem move [AnalyticMoves] (S : System (X₁) L d) (x : T₁)
    {J : (Z₁).X.IdealSheafData}
    (st : ∀ y, J.stalk y = Ideal.span {linearSection (Z₁) (d₁) x.val.2 y})
    (sn : (Z₁).π.SNCAt (liftAmbient W M x.val.1).val.support (fun _ : Unit => J)) :
    CanMove (fun y : T₁ => y.val.2) ∅ x := by
  obtain ⟨T,i,hi⟩ := (reg_total (Y := Z₁) (d := d₁)
    (fun i => (S.reg i).pull (c₁).hom)).exists_isHypersurface
  obtain ⟨f,hf,em,e,sur⟩ := cover (d := d) hi
  have hp : (P₀) (i (f x).support) = (liftAmbient W M x.val.1).val.support := by
    rw [← support_pt,← support_pt,hf]
    exact congrArg Scheme.pt.support (pair_fst _ _)
  rw [← hp] at sn
  have h := at_slice (d₁) hi (f x) (component x.val.2) (e x) st sn
  have c : Continuous (fun v : Space ι => (Params.mkPt (τ₀) (component v)).val) :=
    continuous_subtype_val.comp ((coordSpace (Option ι)).symm.continuous.comp cont_component)
  exact CanMove.pullback (i := f) (h.canMove (x := f x)) c e
    (IsEmbedding.of_comp (em.continuous.prodMk continuous_subtype_val.snd) continuous_fst em) sur

#print axioms move
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
