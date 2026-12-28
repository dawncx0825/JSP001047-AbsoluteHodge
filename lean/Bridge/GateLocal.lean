module
public import Bridge.GateModels
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 420000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Disk.Arc
open OAI.NumberTheory.Transcendence.MumfordTate.M.Pencil
variable {W H : Hall} [Algebra ℚ W.A] {M : AffineCompactification H.A} {n a : ℕ}
    {ι : Type} [Fintype ι] (F : Pass W H)
local notation "Y₀" => M.baseChange F.ψ

theorem gate_local [PathConnectedSpace (M.U.pt (H.seat (H.loc H.zero)))] (pos : 0 < a) (pt : F.Pointed) (inj : Function.Injective W.a) (j : MovingJet (Y₀) n)
    (e : 2*(a:ℤ) = (M.d : ℤ))
    (d : Option ι → (ambient (Y₀)).X.Raw) (reg : ∀ i, j.L.Reg (d i))
    (A B D : Data ι W.A)
    (zero : linearSection (ambient (Y₀)) d A = j.w)
    (jet : linearSection (ambient (Y₀)) d B = j.g)
    (E : Gate.Configuration (Y₀) a (linearSection (ambient (Y₀)) d D))
    (s : W.A →ₐ[ℚ] ℂ) (base : ∀ t, s t = W.a t)
    (G : VanPacket (cone W (Y₀) d) (Arc.Space ι)) (param : ∀ x, G.f x = x.val.2)
    (ho : IsOpen G.good) (cut : Through (atPoint s D) G.good)
    {v : ι → ℂ} {N : Set (G.PB v)} (oneFiber : OneFiber G v (M.d+1 : ℕ))
    (conn : IsPathConnected G.good) (pl : IsPencil (M.d+1) G.f G.good v N)
    :

    ∃ A : PencilModel H M a, RelatedCycles A ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Puiseux.sector r, ∃ sp : Before (i := 2*(a:ℤ)) A,
        NearSpecial A sp z := by
  have hx : atPoint s D ∈ G.good := by
    obtain ⟨f,ne,h⟩ := cut
    exact h _ ne
  let x : G.good := ⟨_,hx⟩
  have : Module.Finite ℚ (coreAt G ((Y₀).d+1 : ℕ) x) :=
    core_finite G (finite_fiber E.st s base G param hx) _
  have := M.ft
  have geo : LocalPencil G v (M.d+1) N := ⟨pl,isPathConnected_iff_pathConnectedSpace.mp conn⟩
  obtain ⟨u,P,Q,K,ir⟩ := local_sweep inj j e d reg A B D zero jet E.st E.ok s base G param ho cut geo oneFiber x
  let L : PencilModel H M a := ⟨W,F,pt,inj,n,j,_,boundary (Y₀),_,_,
    (ambient (Y₀)).π.reg_sum_spCoord reg _,varying_reg _ reg u,P,Q,K⟩
  exact ⟨L,decorated_cycles L pos (by omega) ⟨E⟩ ir,betti_at_boundary e L⟩

#print axioms gate_local
end AbsoluteHodge.Bridge.Affine.Pencil

