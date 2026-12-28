module
public import Bridge.GateMap
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 175000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open SFT Polynomial
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)
local notation "x₁" => Q.F.ψ.comp P.F.ψ
local notation "M₁" => M.baseChange (x₁)
local notation "b₁" => Sp.map Q.C.gate.ψ
local notation "f₁" => cylinderMap M (x₁)

local notation "t₀" => Q.H.seat (Q.H.loc Q.H.zero)

theorem gate_connected {X : SchFT W.A} {H : Hall} {F : Pass H W}
    (pt : F.Pointed) [PathConnectedSpace (X.pt (W.seat (W.loc W.zero)))] :
    PathConnectedSpace ((X.baseChange (Sp.map F.ψ)).pt (H.seat (H.loc H.zero))) := by
  have eq : (Sp.map F.ψ).pt (H.seat (H.loc H.zero)) = W.seat (W.loc W.zero) :=
    F.seatOfEq ((F.loc_lift H.zero).symm.trans (congrArg W.loc pt))
  have e := (X.cart (Sp.map F.ψ)).isHomeomorph_an eq
  exact e.homeomorph.symm.surjective.pathConnectedSpace e.homeomorph.symm.continuous

theorem Ramified.connected [PathConnectedSpace (M.U.pt (W.seat (W.loc W.zero)))] :
    PathConnectedSpace ((M₁).bar.pt (t₀)) := by
  have : PathConnectedSpace (M.bar.pt (W.seat (W.loc W.zero))) := by
    refine pathConnectedSpace_pt_of_snc M.snc M.j ?_ (W.seat (W.loc W.zero))
    exact fun x h => (M.range x).mpr h
  exact gate_connected (X := M.bar) (F := P.F.comp Q.F) (P.pt.comp Q.pt)

theorem Ramified.member_dim (y : Q.member.X) :
    Q.member.π.rdim y = M.d := by
  have : Smooth P.fibers.π := P.transverse.smooth
  have t := (P.fibers.cart (Sp.map Q.k.ψ)).pb
  have : Smooth Q.main.π := MorphismProperty.of_isPullback (P := @Smooth) t P.transverse.smooth
  rw [Scheme.Hom.rdim_baseChange Q.gateMain.pb,Scheme.Hom.rdim_baseChange t]
  exact P.dim _

#print axioms Ramified.connected
#print axioms Ramified.member_dim
end AbsoluteHodge.Bridge.Affine.Pencil
