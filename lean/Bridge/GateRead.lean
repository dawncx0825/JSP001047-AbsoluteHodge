module
public import Bridge.GateTest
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


local notation "t₀" => Q.H.seat (Q.H.loc Q.H.zero)
local notation "s₀" => Q.C.W.seat (Q.C.W.loc (Q.C.gate.lift Q.H.zero))

theorem Ramified.gate_read {Z : SchFT Q.H.A} (i : Z ⟶ Q.member) :
    (Q.arrow.an (s₀)).comp (endpointMap i) =
      (Q.gateHost.an (Q.C.gate.seatOfEq (Q.C.gate.loc_lift Q.H.zero).symm)).comp ((Q.gateMap.an (t₀)).comp (i.an (t₀))) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change Q.arrow.hom.pt (Q.gateMain.hom.pt (i.hom.pt x.val)) =
    Q.gateHost.hom.pt (Q.gateMap.hom.pt (i.hom.pt x.val))
  rw [← Scheme.pt.pt_comp Q.gateMain.hom,← Scheme.pt.pt_comp Q.gateMap.hom,
    Q.gateMap_square.w]

theorem Ramified.gate_test [PathConnectedSpace (M.U.pt (W.seat (W.loc W.zero)))]
    (pos : 0 < a) (eq : M.d = 2*a) (G : Gate.Configuration M a h) :
    ∃ (Z : SchFT Q.H.A) (i j : Z ⟶ Q.member), Smooth Z.π ∧ IsProjective Z.π ∧
      ConnectedSpace (Z.pt (t₀)) ∧ (∀ z, Z.π.rdim z = a) ∧
      ((Q.arrow.an (s₀)).comp (endpointMap i)).Homotopic
        ((Q.arrow.an (s₀)).comp (endpointMap j)) ∧
      pullH ℚ (endpointMap i) M.d ≠ pullH ℚ (endpointMap j) M.d := by
  obtain ⟨Z,i,j,sm,pr,co,dim,hom,diff⟩ := Q.algebraic_test pos eq G
  refine ⟨Z,i,j,sm,pr,co,dim,?_,?_⟩
  · rw [Q.gate_read i,Q.gate_read j]
    exact (ContinuousMap.Homotopic.refl _).comp hom
  · have surj := (pullH_bijective ℚ _ (Q.gateMain.isHomeomorph_an (Q.C.gate.seatOfEq (Q.C.gate.loc_lift Q.H.zero).symm)) M.d).2
    intro same
    apply diff
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := surj x
    rw [← pullH_comp_apply,← pullH_comp_apply]
    exact DFunLike.congr_fun same y

#print axioms Ramified.gate_test
end AbsoluteHodge.Bridge.Affine.Pencil
