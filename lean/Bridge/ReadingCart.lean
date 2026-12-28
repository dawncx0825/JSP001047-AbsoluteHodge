module
import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.PD.DualB
public import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
/-! Poincaré pairing under a change of the base scheme. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Reading
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open OAI.NumberTheory.Transcendence Cell

open Betti SFT
set_option maxHeartbeats 1900000
variable {S T : Scheme.{0}} {u : T ⟶ S} {s : S.pt ℂ} {t : T.pt ℂ}
    {D X U : SFT S} {D' X' U' : SFT T}
    {b : D ⟶ X} {j : U ⟶ X} {b' : D' ⟶ X'} {j' : U' ⟶ X'} {d : ℕ}
    {cd : Cart u D' D} {cx : Cart u X' X} {cu : Cart u U' U}

theorem holomorphic (c : Cart u U' U) (e : u.pt t = s) (x : U'.pt t) :
    Analytic.HolIsoAt (c.an e) x :=
  let y := c.pb.anHomeomorph e
  ⟨c.pb.regAt_anHomeomorph e x, y.symm, c.pb.regAt_anHomeomorph_symm e _,
   .of_forall fun _ => y.symm_apply_apply _, .of_forall fun _ => y.apply_symm_apply _⟩

theorem pair_cart [AnRegular] [Poincare] (P : PDPair b j d)
    (hc : cd.Comm cx b' b) (ho : cu.Comm cx j' j) (e : u.pt t = s)
    {i l : ℤ} (il : i+l=2*d)
    (x : (single U).HB s ℚ i) (y : (Cell.pair b).HB s ℚ l) :
    dualPairB t ℚ b' j' d il ((Along.singleCart cu).pullB ℚ i e x)
      ((Along.pairCart b' b cd cx hc).pullB ℚ l e y) =
      dualPairB s ℚ b j d il x y := by
  rw [dualPairB_apply,dualPairB_apply,Along.singleB_pullB_cart,Along.pairB_pullB_cart]
  exact ((P.of_cart hc ho).compactPair t).dualPair_relPullH il (P.compactPair s)
    _ _ (hc.an e) _ (ho.an e) (cu.ptHomeo e).bijective (holomorphic cu e) _ _

#print axioms holomorphic
#print axioms pair_cart
end AbsoluteHodge.Bridge.Affine.Reading
