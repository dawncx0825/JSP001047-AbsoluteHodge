module
public import Bridge.SharpIrred
public import Bridge.SharpConeMap
/-! From a sharp pencil in the complete parameter space to the actual
ramified marked primitive quotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Disk.Arc
variable {W : Hall} [Algebra ℚ W.A] {M : AffineCompactification W.A} {n a : ℕ}
    {ι : Type} [Fintype ι]

theorem sharp_sweep (inj : Function.Injective W.a) (j : MovingJet M n)
    (e : 2*(a:ℤ) = (M.d : ℤ))
    (d : Option ι → (ambient M).X.Raw) (reg : ∀ i, j.L.Reg (d i))
    (A B D : Data ι W.A)
    (zero : linearSection (ambient M) d A = j.w)
    (jet : linearSection (ambient M) d B = j.g)
    {κ : Type} [Finite κ] {walls : κ → (ambient M).X.IdealSheafData}
    {J : (ambient M).X.IdealSheafData}
    (st : ∀ x, J.stalk x = Ideal.span {linearSection (ambient M) d D x})
    (sn : (ambient M).π.SNC (fun k => Option.elim k J walls))
    (s : W.A →ₐ[ℚ] ℂ) (base : ∀ t, s t = W.a t)
    (G : VanPacket (cone W M d) (Arc.Space ι)) (param : ∀ x, G.f x = x.val.2)
    (ho : IsOpen G.good) (cut : Through (atPoint s D) G.good)
    {v : ι → ℂ} {N : Set (G.PB v)} (sharp : G.SharpPencil v (M.d+1) N)
    (x : G.good) [Module.Finite ℚ (G.E ℚ (M.d+1 : ℕ) x)] :
    ∃ (u : Option ι → Polynomial W.A)
      (P : Sweep W j walls (linearSection (ambient M) d D) (varying (ambient M) d u))
      (Q : Ramified P a) (K : Primitive Q), IrredAtHome Q.C K.V.toArithmeticSystem := by
  have odd : Odd (M.d+1) := ⟨a,by omega⟩
  obtain ⟨m,γ,hγ⟩ := sharp_loops sharp odd x
  obtain ⟨u,P,Q,K,S,g,c,eq,_,one,ok,_,conn,cap,ne,val⟩ :=
    prescribed_sweep inj j e d reg A B D zero jet st sn s base ho cut γ
  refine ⟨u,P,Q,K,Q.sharp K (coneIncidence d G param) (coeff A B D u) eq one ok g
    (fun z => c.eval (z^Q.r)) ne ?_ ?_ cap⟩
  · have es : W.a.toRingHom = (s : W.A →+* ℂ) := RingHom.ext (fun t => (base t).symm)
    rw [es]
    exact val
  · rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add]
    exact hγ

#print axioms sharp_sweep
end AbsoluteHodge.Bridge.Affine.Pencil
