module
public import Bridge.DyadicMatch

/-! The étale specialization intertwines every tangential transport at all 2-power levels. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux
open Betti Disk Disk.Shore Cell
open Topology Scheme.pt Polynomial Analytic
attribute [local instance] AnRegular.assembled ZigComparison.assembled ArtinKit.assembled Ramified.clockAlg
set_option maxHeartbeats 2200000

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ}
    (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "F₀" => total A.sweep.I
local notation "c₀" => Sp.pt (A.Q.axis 0)
local notation "idC" => Sp.pt (RingHom.id ℂ)
local notation "D₀" => A.Q.H
local notation "C₀" => A.Q.C
local notation "T₀" => A.Q.T
local notation "H₀" => A.Q.rail.toDefinesArithmeticTransport.ready
local notation "J₀" => comap Complex.im atTop
namespace PencilModel

open Deep
attribute [local instance] large_im
variable {w : ℂ} (hw : A.Q.C.Good A.Q.H.zero w)
    (l : A.stalkAt w)
    (σ : ℂ ≃+* ℂ) (k : ∀ t, σ (A.Q.H.loc A.Q.H.zero t) = A.Q.H.loc A.Q.H.zero t)
    (r : A.Q.C.W.Route (A.pin w) (A.pin w))
    (hr : Transports (A.Q.C.setting A.Q.H.zero w) (A.Q.C.setting A.Q.H.zero w) σ.toRingHom r)
    {N : ℕ} [NeZero N] {i : ℤ}

local notation "ρ" => A.Q.centralAction σ.toRingHom k

include hw hr in
theorem spec_exchange (x : (Q₀).closedFiber.Het (ZMod N) i) :
    (H₀).transportHet N i l l r (A.specValue l x) =
      A.specValue l ((ρ).pullHet (ZMod N) i x) := by
  let y := (ρ).pullHet (ZMod N) i x
  obtain ⟨L,_,_,_,b,f,g,e,d,hf,hg,hfg,ex,ey,near⟩ := (Q₀).transport_near σ k x
  have cf := A.near_chart b f (hfg.mono fun _ h => h.1) hf ex
  have cg := A.near_chart b g (hfg.mono fun _ h => h.2) hg ey
  obtain ⟨z,⟨_,s,t,es,et,ht⟩,hs,hu,⟨u,hx⟩,⟨v,hy⟩⟩ :=
    (near.and (cf.and (cg.and ((A.moves_spec l x).and (A.moves_spec l y))))).exists
  let m := A.defaultLeg z
  have eqx := (A.read_bij m).injective ((hx m).trans (hs s es u m).symm)
  have eqy := (A.read_bij m).injective ((hy m).trans (hu t et v m).symm)
  have a1 := congrArg (A.carry m l) eqx
  have a2 := congrArg (A.carry m l) eqy
  rw [A.carry_mul,A.carry_id] at a1 a2
  change _ = A.specValue l y
  rw [a1,a2]
  exact (ht m).2 w hw l r hr

include hw hr in
theorem tower_exchange (i : ℤ) :
    ((H₀).transportTower 2 i l l r).comp (A.specTower l i) =
      (A.specTower l i).comp ((ρ).pullEtTower 2 i) :=
  ATower.Hom.ext fun _ v => A.spec_exchange hw l σ k r hr v

include hw hr in
theorem et_exchange (x : (Q₀).closedFiber.ET 2 i) :
    ((H₀).transportTower 2 i l l r).rat ((A.specTower l i).rat x) =
      (A.specTower l i).rat ((ρ).pullET 2 i x) := by
  have h := congrArg (fun u => u.rat x) (A.tower_exchange hw l σ k r hr i)
  rw [ATower.Hom.comp_rat,ATower.Hom.comp_rat,LinearMap.comp_apply,LinearMap.comp_apply] at h
  exact h

#print axioms spec_exchange
#print axioms et_exchange
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
