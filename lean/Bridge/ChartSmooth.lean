module
public import Bridge.ChartThrough
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Eval
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Chart
open AlgebraicGeometry CategoryTheory Limits Set Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Betti SFT
open Scheme.Hom Scheme.pt Analytic MumfordTate.M.Pencil
set_option maxHeartbeats 520000
variable {ι : Type} [Fintype ι] {Y : SchFT ℂ}
local notation "V" => Params ι ℂ

open IsLocalRing LineBundle Scheme.IdealSheafData MumfordTate.M.Cultivation
set_option maxHeartbeats 1600000
local notation "Λ" => MvPolynomial ι ℂ
local notation "π₀" => (MvPolynomial.C : ℂ →+* Λ)
local notation "A₀" => Y.baseChange (Sp.map π₀)
local notation "p₀" => SFT.Cart.hom (Y.cart (Sp.map π₀))

local notation "τ₁" => Sp.pt (RingHom.id ℂ)

def coordSpace (ι : Type) [Fintype ι] : (Params ι ℂ).ratPt ≃ₜ (ι → ℂ) where
  toEquiv := Params.ptEquiv (Sp.pt (RingHom.id ℂ))
  continuous_toFun := continuousCoords
  continuous_invFun := by
    change Continuous (fun v : ι → ℂ => Params.mkPt (Sp.pt (RingHom.id ℂ)) v)
    apply continuous_induced_rng.mpr
    apply Sp.continuous_pt
    intro p
    change Continuous (fun v : ι → ℂ => MvPolynomial.eval₂Hom (Sp.pt (RingHom.id ℂ)).toRingHom v p)
    rw [Sp.toRingHom_pt]
    exact p.continuous_eval

def pair (Y : SchFT ℂ) (ι : Type) [Fintype ι] :
    Y.ratPt × (ι → ℂ) ≃ₜ (Y.prod (Params ι ℂ)).ratPt :=
  ((Homeomorph.refl _).prodCongr (coordSpace ι).symm).trans (prodPtHomeo _ _ _).symm

theorem pair_fst (x : Y.ratPt) (v : ι → ℂ) :
    (p₀).pt (pair Y ι (x,v)).val = x.val :=
  congrArg Subtype.val (fst_pairPt ..)

theorem pair_snd (x : Y.ratPt) (v : ι → ℂ) :
    (A₀).π.pt (pair Y ι (x,v)).val = (Params.mkPt (τ₁) v).val :=
  congrArg Subtype.val (snd_pairPt ..)

theorem pair_eval (d : ι → Y.X.Raw) (x : Y.ratPt) (v : ι → ℂ) :
    (pair Y ι (x,v)).val.eval (total Y d) = ∑ i, v i * x.val.eval (d i) := by
  have ev (j : ι) : (Params.mkPt (τ₁) v).val.toRingHom (MvPolynomial.X j) = v j :=
    congrFun (Params.coord_mkPt _ v) j
  let z : (A₀).X.pt ℂ := (pair Y ι (x,v)).val
  have e₁ : (p₀).pt z = x.val := pair_fst x v
  have e₂ : (A₀).π.pt z = (Params.mkPt (τ₁) v).val := pair_snd x v
  change z.eval _ = _
  rw [total,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,eval_spCoord,e₂,ev,← Scheme.pt.eval_pt,e₁]

#print axioms pair_eval
end AbsoluteHodge.Bridge.Affine.Pencil.Chart
