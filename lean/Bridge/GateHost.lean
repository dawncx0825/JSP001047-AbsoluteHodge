module
public import Bridge.GateMeet

/-! A Cartesian model of the host above parameter one. -/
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


theorem Ramified.at_gate :
    (b₁) ≫ Sp.map Q.baseMap = Sp.map (x₁) := by
  have eq : Q.C.gate.ψ.comp Q.baseMap = (x₁) := by
    change (Q.C.gate.ψ.comp Q.clockMap).comp Polynomial.C = _
    rw [show Q.C.gate.ψ.comp Q.clockMap = (x₁).comp (evalRingHom 1) from Q.gate_time]
    exact RingHom.ext fun x => by simp
  rw [← Sp.map_comp,eq]

def Ramified.gateHost : SFT.Cart (b₁) (ambient (M₁)) Q.host := by
  have e : (f₁) ≫ (ambient M).π = ((ambient (M₁)).π ≫ (b₁)) ≫ Sp.map Q.baseMap := by
    rw [Category.assoc,Q.at_gate,(cylinder_square M (x₁)).w]
  let g := Q.cart.lift _ _ e
  refine ⟨g,?_⟩
  refine .of_right ?_ (show g ≫ Q.host.π = _ from Q.cart.lift_snd ..) Q.cart
  rw [show g ≫ Q.toAmbient = (f₁) from Q.cart.lift_fst ..,Q.at_gate]
  exact cylinder_square M (x₁)

theorem Ramified.gate_base :
    Q.gateHost.hom ≫ Q.toAmbient = (f₁) := Q.cart.lift_fst ..

theorem Ramified.gate_family :
    Q.gateHost.hom ≫ Q.toFamily.hom = (f₁) ≫ sectionAt (ambient M) 1 := by
  apply ((ambient M).cart (Sp.map (Polynomial.C : W.A →+* W.A[X]))).pb.hom_ext
  · rw [Category.assoc,Category.assoc]
    change Q.gateHost.hom ≫ Q.toAmbient = (f₁) ≫ sectionAt (ambient M) 1 ≫ projY (ambient M)
    rw [Q.gate_base,section_proj,Category.comp_id]
  · have ht : sectionAt (ambient M) 1 ≫ (family (ambient M)).π =
        (ambient M).π ≫ Sp.map (evalRingHom 1) :=
      ((ambient M).cart (Sp.map Polynomial.C)).pb.lift_snd ..
    rw [Category.assoc,Category.assoc]
    change Q.gateHost.hom ≫ Q.toFamily.hom ≫ (family (ambient M)).π = (f₁) ≫ sectionAt (ambient M) 1 ≫ _
    rw [ht,← Category.assoc (f₁),(cylinder_square M (x₁)).w,Category.assoc,Q.toFamily.over,
      ← Category.assoc,Q.gateHost.over,Category.assoc]
    simp only [← Sp.map_comp]
    exact congrArg (fun r => (ambient (M₁)).π ≫ Sp.map r) Q.gate_time

#print axioms Ramified.gateHost
#print axioms Ramified.gate_family
end AbsoluteHodge.Bridge.Affine.Pencil
