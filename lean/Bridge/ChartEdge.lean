module
public import Bridge.ChartCross
public import Bridge.ChartPacket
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

open Scheme.IdealSheafData

theorem linear_value {K : Type} [CommRing K] (X : SchFT K)
    (a : Option ι → X.X.Raw) (r : K →+* ℂ) (v : Space ι) (x : X.pt (Sp.pt r)) :
    ∀ z : (X.baseChange (Sp.map r)).ratPt,
      (X.cart (Sp.map r)).hom.pt z.val = x.val →
      z.val.eval (linearSection (X.baseChange (Sp.map r))
        (fun i => (X.cart (Sp.map r)).hom.rawMap (a i)) v) =
      ∑ i, component v i * x.val.eval (a i) := by
  intro z e
  simp only [linearSection,map_sum,map_mul,eval_spCoord,z.property,Sp.toRingHom_pt,
    RingHom.id_apply,← Scheme.pt.eval_pt,e]

theorem transverse.at_zero {a : Option ι → Y.X.Raw} {v : Space ι}
    (tr : transverse Y a v.1) (x : Y.ratPt)
    (hb : x.val.eval (a none) = 0) (hz : x.val.eval (linearSection Y a v) = 0)
    {J : Y.X.IdealSheafData} (e : ∀ z, J.stalk z = Ideal.span {linearSection Y a v z}) :
    Y.π.SNCAt x.val.support (fun _ : Unit => J) := by
  obtain ⟨I,E,sn,st,se⟩ := tr
  let b := Y.π.linCombo v.1 (a ∘ some)
  have eq : linearSection Y a v = b + Y.π.spCoord v.2 * a none := by
    rw [linearSection,Fintype.sum_option,add_comm];rfl
  rw [eq,map_add,map_mul,hb,mul_zero,add_zero] at hz
  apply rotated (sn.sncAt _) (b _) (a none _) (Y.π.spCoord v.2 _)
  · exact fun u => (x.val.eval_ne_zero_iff _).mpr u hz
  · exact fun u => (x.val.eval_ne_zero_iff _).mpr u hb
  · rintro (_ | _)
    · exact se _
    · exact st _
  · rw [e,eq];rfl

set_option backward.isDefEq.respectTransparency false in
theorem edge_move [AnalyticMoves] (S : System (X₁) L d) (v : ι → ℂ)
    (tr : transverse (Z₁) (d₁) v)
    (p : PB (fun x : T₁ => x.val.2) v)
    (hx : p.val.1.val.1.val.eval (d none) = 0) :
    CanMove (proj (fun x : T₁ => x.val.2) v) ∅ p := by
  let x := p.val.1
  let z := liftAmbient W M x.val.1
  have h : (c₁).hom.pt z.val = x.val.1.val :=
    congrArg Subtype.val ((liftAmbient W M).symm_apply_apply x.val.1)
  have e : x.val.2.1 = v := congrArg Prod.fst p.property
  obtain ⟨J,st⟩ := exists_ideal_line ((Z₁).π.reg_sum_spCoord
    (fun i => (S.reg i).pull (c₁).hom) (component x.val.2))
  have ht : transverse (Z₁) (d₁) x.val.2.1 := by rw [e];exact tr
  have sm := transverse.at_zero (Y := Z₁) (a := d₁) (v := x.val.2) ht z
    ((eval_base x.val.1 (d none)).trans hx)
    ((linear_value (X₁) d W.a.toRingHom x.val.2 x.val.1 z h).trans x.property) st
  exact CanMove.pullback_subtype (p := p) (q := fun x : T₁ => x.val.2) (j := line v)
    (t := ∅) (move S x st sm) (line v).continuous

#print axioms edge_move
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
