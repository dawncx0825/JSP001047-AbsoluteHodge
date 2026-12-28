module
public import Bridge.RelativePrimitive
public import Bridge.OrbitRealDetector
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Puiseux Cell
open Disk.Layers.Front
variable {W : Hall} {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} {j : MovingJet M n}
    {D : ι → (ambient M).X.IdealSheafData} {h : (ambient M).X.Raw}
    {u : (family (ambient M)).X.Raw} {P : Sweep W j D h u} {Q : Ramified P a}
open Matrix Disk Disk.Projection RankTest.Tate Betti
attribute [local instance] AnRegular.assembled Poincare.assembled

abbrev Ramified.member (Q : Ramified P a) := Q.main.baseChange (Sp.map Q.C.gate.ψ)

def restriction {Z : SchFT Q.H.A} (i : Z ⟶ Q.member) (v : Fin Q.rank × Unit → ℚ) :=
  Cell.pullB (Q.H.seat (Q.H.loc Q.H.zero)) ℚ (M.d : ℤ) (singleMap i)
    (atGate Q.m (Along.singleCart (Q.main.cart (Sp.map Q.C.gate.ψ))) Q.H.zero
      (fun t => v (t,())))

theorem Primitive.supply (B : Primitive Q) (e : 2*(a:ℤ) = (M.d : ℤ))
    (ir : IrredAtHome Q.C B.V.toArithmeticSystem) {Z : SchFT Q.H.A}
    [Smooth Z.π] [IsProjective Z.π] [ConnectedSpace (Z.pt (Q.H.seat (Q.H.loc Q.H.zero)))]
    (dim : ∀ z, Z.π.rdim z = a) (i j : Z ⟶ Q.member)
    (same : ∀ v, Restricted Q.arrow Q.m (Q.C.gate.lift Q.H.zero) v →
      restriction i v = restriction j v)
    (diff : ∃ v, restriction i v ≠ restriction j v) : DualSupply Q.C B.V := by
  let := BettiMarkingLaws.holds
  let := MarkedGeneratorLaws.holds
  have := IsProjective.isProper Z.π
  have hz := Disk.Projection.admissible (H := Q.H) (Z := Z)
  have hx := Q.admissible.2
  have sq := (Q.main.cart (Sp.map Q.C.gate.ψ)).pb
  have t := (P.fibers.cart (Sp.map Q.k.ψ)).pb
  have : Smooth Q.member.π := MorphismProperty.of_isPullback (P := @Smooth) sq
    (MorphismProperty.of_isPullback (P := @Smooth) t P.transverse.smooth)
  have : IsProjective Q.member.π :=
    IsProjective.of_isPullback sq (IsProjective.of_isPullback t P.proj)
  have hy := Disk.Projection.admissible (H := Q.H) (Z := Q.member)
  obtain ⟨m,T,hm,_,hu,hb⟩ := top_rail 2 e.symm dim hz
  let c := Q.main.cart (Sp.map Q.C.gate.ψ)
  obtain ⟨l,hl⟩ := gate_restriction Q.m m (Along.singleCart c) (singleMap i)
    hx hy hz Q.rail hm (Along.isCart_singleCart c)
  obtain ⟨r,hr⟩ := gate_restriction Q.m m (Along.singleCart c) (singleMap j)
    hx hy hz Q.rail hm (Along.isCart_singleCart c)
  let f := HodgeSystem.Map.id (Q.R.tensor (HodgeSystem.tate 2 Q.C.W a))
  have eq (v) : l.β *ᵥ (narrow f *ᵥ v) = r.β *ᵥ (narrow f *ᵥ v) ↔
      restriction i v = restriction j v := by
    have nv : narrow f *ᵥ v = fun j => v (j,()) := by
      funext j
      change ((1 : Matrix _ _ ℚ) *ᵥ v) (j,()) = _
      rw [one_mulVec]
    unfold restriction
    rw [nv,hl,hr,(m.b Q.H.zero).equivFun.symm.injective.eq_iff]
  obtain ⟨v,hv⟩ := diff
  have : Nonempty (Fin B.rank) := by
    by_contra! empty
    exact hv (same v ((B.ker _ v).mp (Subsingleton.elim ..)))
  obtain ⟨δ,nz,_⟩ := descend_difference B.out B.epi l r
    (fun v hv => (eq v).mpr (same v ((B.ker _ v).mp hv))) ⟨v,mt (eq v).mp hv⟩
  have top : ∃ k : Marking Q.H Unit (single Z) (2*(a:ℤ)), k.DefinesRail T := by
    rw [e]
    exact ⟨m,hm⟩
  obtain ⟨k,hk⟩ := top
  exact DualSupply.of_restriction B.pol Q.faithful inferInstance inferInstance dim hk hu hb ir δ nz

#print axioms Primitive.supply
end AbsoluteHodge.Bridge.Affine.Pencil
