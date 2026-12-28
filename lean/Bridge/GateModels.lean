module
public import Bridge.GateRead
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 420000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Gate
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)

abbrev Decorated : Prop :=
  Nonempty (Configuration (M.baseChange A.F.ψ) a A.h)

theorem decorated_models (inj : Function.Injective W.a) (M : AffineCompactification W.A)
    (dim : M.d = 2*a) :
    ∀ᶠ n : ℕ in atTop, ∃ A : PencilModel W M a, A.n = n ∧ Decorated A := by
  filter_upwards [choose_gate inj M dim] with n ch
  obtain ⟨D,f,j,h,pt,hi,rh,⟨conf⟩⟩ := ch
  have := M.ft
  obtain ⟨P⟩ := sweep_at_one hi j rh (reg_zero _) conf.st conf.ok
  obtain ⟨Q⟩ := P.unipotent (a := a) (by change 2*(a:ℤ) = (M.d:ℤ);omega)
  obtain ⟨B⟩ := Q.primitive
  exact ⟨⟨D,f,pt,hi,n,j,_,_,_,_,rh,reg_zero _,P,Q,B⟩,rfl,⟨conf⟩⟩

variable [PathConnectedSpace (M.U.pt (W.seat (W.loc W.zero)))]
theorem decorated_test (pos : 0 < a) (dim : M.d = 2*a) (G : Decorated A) :
    ∃ (Z : SchFT A.Q.H.A) (i j : Z ⟶ A.Q.member),
      Smooth Z.π ∧ IsProjective Z.π ∧
      ConnectedSpace (Z.pt (A.Q.H.seat (A.Q.H.loc A.Q.H.zero))) ∧
      (∀ z, Z.π.rdim z = a) ∧
      (∀ v, Restricted A.Q.arrow A.Q.m (A.Q.C.gate.lift A.Q.H.zero) v →
        restriction i v = restriction j v) ∧
      ∃ v, restriction i v ≠ restriction j v := by
  have : PathConnectedSpace ((M.baseChange A.F.ψ).U.pt (A.H.seat (A.H.loc A.H.zero))) :=
    gate_connected (X := M.U) A.pt
  obtain ⟨Z,i,j,sm,pr,co,d,hom,diff⟩ := A.Q.gate_test pos dim G.some
  exact ⟨Z,i,j,sm,pr,co,d,equal_ambient i j hom,detect_difference i j diff⟩

theorem decorated_rank (pos : 0 < a) (dim : M.d = 2*a) (G : Decorated A) :
    0 < A.B.rank := by
  obtain ⟨Z,i,j,_,_,_,_,same,v,hv⟩ := decorated_test A pos dim G
  by_contra h
  have : IsEmpty (Fin A.B.rank) := ⟨fun j => h (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
  exact hv (same v ((A.B.ker _ v).mp (Subsingleton.elim ..)))

theorem decorated_cycles (pos : 0 < a) (dim : M.d = 2*a) (G : Decorated A)
    (ir : IrredAtHome A.Q.C A.B.V.toArithmeticSystem) : RelatedCycles A := by
  obtain ⟨Z,i,j,sm,pr,co,d,same,diff⟩ := decorated_test A pos dim G
  exact ⟨ir,Z,sm,pr,co,i,j,d,same,diff⟩

#print axioms decorated_models
#print axioms decorated_test
#print axioms decorated_rank
#print axioms decorated_cycles
end AbsoluteHodge.Bridge.Affine.Pencil
