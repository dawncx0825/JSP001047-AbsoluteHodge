module
public import Bridge.GateHost
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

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

abbrev Ramified.gateMain := Q.main.cart (b₁)

def Ramified.gateMap : Q.member ⟶ ambient (M₁) :=
  ⟨Q.gateHost.pb.lift (Q.gateMain.hom ≫ Q.arrow.hom) Q.member.π
    (by rw [Category.assoc,Q.arrow.over,Q.gateMain.over]),Q.gateHost.pb.lift_snd ..⟩

theorem Ramified.gateMap_square :
    IsPullback Q.gateMain.hom Q.gateMap.hom Q.arrow.hom Q.gateHost.hom := by
  refine IsPullback.flip (.of_right ?_ (Q.gateHost.pb.lift_fst ..) Q.gateHost.pb.flip)
  rw [Q.arrow.over,Q.gateMap.over]
  exact Q.gateMain.pb.flip

theorem Ramified.gateMap_cut :
    Scheme.Hom.IsHypersurface Q.gateMap.hom ((f₁).rawMap h) := by
  have := Q.closed
  refine ⟨MorphismProperty.of_isPullback Q.gateMap_square inferInstance,?_⟩
  rw [← Spread.Tower.ker_comap Q.gateMap_square,Q.ideal,← comap_comp,Q.gate_family,comap_comp]
  exact stalk_section _ P.endpoint

#print axioms Ramified.gateMap_square
#print axioms Ramified.gateMap_cut
end AbsoluteHodge.Bridge.Affine.Pencil
