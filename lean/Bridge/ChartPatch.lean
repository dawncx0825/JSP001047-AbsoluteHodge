module
public import Bridge.ChartEdge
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


theorem patch [Connectivity] [AnalyticMoves] [IsProper (ambient M).π] [Smooth (ambient M).π]
    [ConnectedSpace ((ambient M).pt (Sp.pt W.a.toRingHom))]
    (S : System (X₁) L d) {m : ℕ} (dim : ∀ x, (X₁).π.rdim x = m)
    {I : (X₁).X.IdealSheafData} (sn : (X₁).π.SNC (fun _ : Unit => I))
    (st : ∀ z, I.stalk z = Ideal.span {d none z}) {D : Space ι}
    (h : D ∈ Chart.regular (X₁) W.a.toRingHom d) :
    ∃ (G : VanPacket (T₁) (Space ι)) (v : ι → ℂ) (N : Set (PB G.f v)),
      (∀ x, G.f x = x.val.2) ∧ IsOpen G.good ∧ Through D G.good ∧
      IsPathConnected G.good ∧ G.marked = ∅ ∧
      transverse (Z₁) (d₁) v ∧ IsPencil m G.f G.good v N := by
  obtain ⟨G,pr,op,cut,cn,sub,empty⟩ := packet S (S.principal W.a.toRingHom D h)
  obtain ⟨q,n,e⟩ := general S W.a.toRingHom sn st
  obtain ⟨v,N,tr,pl⟩ := line_pencil S dim (F := G.f) pr cut sub (P := transverse (Z₁) (d₁)) n
    (fun v hv => ⟨e v hv,by
      rw [show (⇑G.f) = (fun x : T₁ => x.val.2) from funext pr]
      exact edge_move S v (e v hv)⟩)
  exact ⟨G,v,N,pr,op,cut,cn,empty,tr,pl⟩

#print axioms patch
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
