module
public import Bridge.GateConnected
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 420000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Polynomial
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} (Q : Ramified P a)
local notation "x₁" => Q.F.ψ.comp P.F.ψ
local notation "M₁" => M.baseChange (x₁)
local notation "b₁" => Sp.map Q.C.gate.ψ
local notation "f₁" => cylinderMap M (x₁)


open Gate
local notation "t₀" => Q.H.seat (Q.H.loc Q.H.zero)
local notation "s₀" => Q.C.W.seat (Q.C.W.loc (Q.C.gate.lift Q.H.zero))

theorem Ramified.algebraic_test [PathConnectedSpace (M.U.pt (W.seat (W.loc W.zero)))]
    (pos : 0 < a) (eq : M.d = 2*a) (G : Configuration M a h) :
    ∃ (Z : SchFT Q.H.A) (i j : Z ⟶ Q.member), Smooth Z.π ∧ IsProjective Z.π ∧
      ConnectedSpace (Z.pt (t₀)) ∧ (∀ z, Z.π.rdim z = a) ∧
      ((Q.gateMap.an (t₀)).comp (i.an (t₀))).Homotopic
        ((Q.gateMap.an (t₀)).comp (j.an (t₀))) ∧
      pullH ℚ (i.an (t₀)) M.d ≠ pullH ℚ (j.an (t₀)) M.d := by
  let : Algebra ℚ Q.H.A := ((algebraMap Q.H.E Q.H.A).comp (algebraMap ℚ Q.H.E)).toAlgebra
  have := Algebra.FiniteType.isNoetherianRing Q.H.E Q.H.A
  have connected : PathConnectedSpace ((M₁).bar.pt (Sp.pt (Q.H.loc Q.H.zero).toRingHom)) := Q.connected
  obtain ⟨C,one,two,last⟩ := Moving.meet (G.pull (x₁)) (Q.H.loc Q.H.zero).toRingHom pos eq
  have cut := Q.gateMap_cut
  have : IsClosedImmersion Q.gateMap.hom := cut.1
  obtain ⟨i,hi⟩ := level_inside cut C.z (levelOne _) one
  obtain ⟨j,hj⟩ := level_inside cut C.z (levelTwo _) two
  obtain ⟨k,hk⟩ := level_inside cut C.w (levelOne _) last
  have : Smooth Q.member.π := MorphismProperty.of_isPullback (P := @Smooth) Q.gateMain.pb
    (MorphismProperty.of_isPullback (P := @Smooth) (P.fibers.cart (Sp.map Q.k.ψ)).pb P.transverse.smooth)
  have := (M₁).projective
  have := C.clZ
  have := C.clW
  have := C.smP
  have := C.smW
  have := C.smZ
  have : Nonempty (C.P.pt (t₀)) := C.meet
  have : PathConnectedSpace (C.Z.pt (t₀)) := C.conn
  have pr : IsProjective C.Z.π := by
    rw [← C.z.over];exact IsProjective.comp_isClosedImmersion ..
  have := IsProjective.isProper C.Z.π
  refine ⟨C.Z,i,j,C.smZ,pr,inferInstance,C.dz,?_⟩
  exact distinguish (t₀) C.z C.w C.u C.v C.pb Q.gateMap i j k hi hj hk
    (fun x => by rw [Q.member_dim,eq,two_mul]) C.dz C.dw C.dp (by omega)

#print axioms Ramified.algebraic_test
end AbsoluteHodge.Bridge.Affine.Pencil
