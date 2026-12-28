module
public import Bridge.ChartInclude
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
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

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

theorem one_fiber (S : System (X₁) L d) (ha : L.IsVeryAmple (X₁).π)
    (G : VanPacket (T₁) (Space ι)) (pr : ∀ x, G.f x = x.val.2)
    (v : ι → ℂ) (tr : transverse (Z₁) (d₁) v) (cof : ((line v ⁻¹' G.good)ᶜ).Finite) :
    OneFiber G v (M.d+1 : ℕ) := by
  have p := projective M
  have := IsProjective.isProper (X₁).π
  have : IsProper (Z₁).π := MorphismProperty.of_isPullback (P := @IsProper)
    (c₁).pb inferInstance
  have hd (x) : (Z₁).π.rdim x = M.d+1 := (rdim_baseChange (c₁).pb x).trans (dimension M _)
  have hg : ((c₁).hom.lineMap L).Reg ((Z₁).π.linCombo v ((d₁) ∘ some)) :=
    (Z₁).π.reg_sum_spCoord (fun i => (S.reg (some i)).pull (c₁).hom) v
  obtain ⟨D,J,sn,st,sg⟩ := tr
  obtain ⟨T,top,f,em,im,sur⟩ := slab st sg hd sn (ha.baseChange (c₁).pb) hg
    ((S.reg none).pull (c₁).hom)
  simpa only [Nat.cast_add,Nat.cast_one] using include_slab G pr v f em im M.d cof sur

#print axioms one_fiber
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
