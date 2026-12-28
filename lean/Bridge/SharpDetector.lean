module
public import Bridge.SharpModel
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open RankTest.Tate
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} {Q : Ramified P a}
    {Z : SchFT Q.H.A} (i k : Z ⟶ Q.member)
local notation "x₀" => Q.C.gate.lift Q.H.zero
local notation "s₀" => Q.C.W.seat (Q.C.W.loc (x₀))
local notation "t₀" => Q.H.seat (Q.H.loc Q.H.zero)

def endpointMap : C(Z.pt (t₀),Q.main.pt (s₀)) :=
  ((Q.main.cart (Sp.map Q.C.gate.ψ)).an
    (Q.C.gate.seatOfEq (Q.C.gate.loc_lift Q.H.zero).symm)).comp (i.an (t₀))

theorem endpoint_read (v : Fin Q.rank × Unit → ℚ) :
    singleB (t₀) ℚ M.d Z (restriction i v) =
      pullH ℚ (endpointMap i) M.d (readFiber Q.m (x₀) ((Layers.Front.unitCopy _).symm v)) := by
  rw [restriction,singleB_pullB,atGate,Along.singleB_pullB_cart,endpointMap,pullH_comp_apply]
  rfl

theorem equal_ambient (hom : ((Q.arrow.an (s₀)).comp (endpointMap i)).Homotopic
    ((Q.arrow.an (s₀)).comp (endpointMap k))) (v : Fin Q.rank × Unit → ℚ)
    (hv : Restricted Q.arrow Q.m (x₀) v) : restriction i v = restriction k v := by
  obtain ⟨w,hw⟩ := hv
  apply (singleB (t₀) ℚ M.d Z).injective
  have eq : readFiber Q.m (x₀) ((Layers.Front.unitCopy _).symm v) =
      pullH ℚ (Q.arrow.an (s₀)) M.d (singleB (s₀) ℚ M.d Q.host w) := by
    rw [← singleB_pullB,hw]
    rfl
  rw [endpoint_read,endpoint_read,eq,← pullH_comp_apply,← pullH_comp_apply,
    pullH_eq_of_homotopic ℚ hom]

theorem detect_difference (diff : pullH ℚ (endpointMap i) M.d ≠ pullH ℚ (endpointMap k) M.d) :
    ∃ v, restriction i v ≠ restriction k v := by
  by_contra! same
  apply diff
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (readFiber Q.m (x₀)).surjective w
  have e := congrArg (singleB (t₀) ℚ M.d Z) (same (Layers.Front.unitCopy _ v))
  rw [endpoint_read,endpoint_read,LinearEquiv.symm_apply_apply] at e
  exact e

#print axioms endpoint_read
#print axioms equal_ambient
#print axioms detect_difference
end AbsoluteHodge.Bridge.Affine.Pencil
