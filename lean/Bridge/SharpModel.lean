module
public import Bridge.SharpPacket
public import Bridge.SharpBetti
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
open OAI.NumberTheory.Transcendence.MumfordTate.M.Pencil
variable {W H : Hall} [Algebra ℚ W.A] {M : AffineCompactification H.A} {n a : ℕ}
    {ι : Type} [Fintype ι] (F : Pass W H)
local notation "Y₀" => M.baseChange F.ψ

theorem sharp_model (pt : F.Pointed) (inj : Function.Injective W.a) (j : MovingJet (Y₀) n)
    (e : 2*(a:ℤ) = (M.d : ℤ))
    (d : Option ι → (ambient (Y₀)).X.Raw) (reg : ∀ i, j.L.Reg (d i))
    (A B D : Data ι W.A)
    (zero : linearSection (ambient (Y₀)) d A = j.w)
    (jet : linearSection (ambient (Y₀)) d B = j.g)
    {κ : Type} [Finite κ] {walls : κ → (ambient (Y₀)).X.IdealSheafData}
    {J : (ambient (Y₀)).X.IdealSheafData}
    (st : ∀ x, J.stalk x = Ideal.span {linearSection (ambient (Y₀)) d D x})
    (sn : (ambient (Y₀)).π.SNC (fun k => Option.elim k J walls))
    (s : W.A →ₐ[ℚ] ℂ) (base : ∀ t, s t = W.a t)
    (G : VanPacket (cone W (Y₀) d) (Arc.Space ι)) (param : ∀ x, G.f x = x.val.2)
    (ho : IsOpen G.good) (cut : Through (atPoint s D) G.good)
    {v : ι → ℂ} {N : Set (G.PB v)} {U : Set (cone W (Y₀) d)}
    (op : IsOpen U) (mov : ∀ x ∉ U, CanMove G.f U x)
    {Z : Type} [TopologicalSpace Z] (p : C(U,Z))
    (hp : IsHomeomorph (fun x : U => (p x,(G.f x).1))) (conn : IsPathConnected G.good)
    (pl : IsPencil (M.d+1) G.f G.good v N)
    (x : G.good) [Module.Finite ℚ (G.E ℚ ((Y₀).d+1 : ℕ) x)] :

    ∃ A : PencilModel H M a, IrredAtHome A.Q.C A.B.V.toArithmeticSystem ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Puiseux.sector r, ∃ sp : Before (i := 2*(a:ℤ)) A,
        NearSpecial A sp z := by
  have sharp := packet_sharp G v op mov p hp conn pl
  obtain ⟨u,P,Q,K,ir⟩ := sharp_sweep inj j e d reg A B D zero jet st sn s base G param ho cut sharp x
  let L : PencilModel H M a := ⟨W,F,pt,inj,n,j,κ,walls,_,_,
    (ambient (Y₀)).π.reg_sum_spCoord reg _,varying_reg _ reg u,P,Q,K⟩
  exact ⟨L,ir,betti_at_boundary e L⟩

#print axioms sharp_model
end AbsoluteHodge.Bridge.Affine.Pencil
