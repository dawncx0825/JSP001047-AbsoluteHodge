module
public import Bridge.PathMeet
public import Bridge.SharpBetti
public import Bridge.CuspTubeRealize

/-! Specialization of compact supports at any marking, via actual
nearby fibers. The columns can be independently extended. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Set Topology
open OAI.NumberTheory.Transcendence Betti IteratedPeriods Analytic
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Shore Disk.Shore.Compact
set_option maxHeartbeats 1400000
attribute [local instance] AnRegular.assembled

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark) {I : Type} [Fintype I]
local notation "G₀" => A.alongFiber x
local notation "J₀" => comap Complex.im atTop
variable (T : Fiber.Tube (A.alongFiber x)) (u : I → subH ℚ (A.alongFiber x).bdry M.d)
    (v : I → Fin A.Q.rank → ℚ) (send : ∀ j, A.Sends x (u j) (v j)) (c : I → ℂ)

include send in
theorem tube_columns_along {y : subH ℂ T.side M.d}
    (h : T.read ℂ M.d y = ∑ j, c j • relExtendH ℚ ℂ (subVal (G₀).bdry) M.d (u j)) :
    ∀ᶠ z in J₀, ∀ ht : A.Meets x T.U z,
      pullH ℂ (A.meetMap x ht) M.d (πH ℂ (subVal T.side) M.d y) =
        ∑ j, c j • extendH ℚ ℂ _ M.d (readFiber A.Q.m (A.penOver x z) (v j)) := by
  obtain ⟨N⟩ := tube_extension (W := W) (G₀) M.d
  obtain ⟨V,op,sub,l,r,eq⟩ := T.shrink_extension u c N h
  have cols (j : I) : A.Gives x (N.map ((G₀).central ℚ M.d (u j))) (v j) :=
    A.sends_gives x (send j) N.op N.sub (N.back _)
  unfold Gives at cols
  filter_upwards [A.near_meets x op sub,A.near_meets x N.op N.sub,eventually_all.mpr cols]
    with z hv hn hz ht
  have g := congrArg (pullH ℂ (A.meetMap x hv) M.d) eq
  rw [← pullH_comp_apply,← pullH_comp_apply,A.meetMap_sub x hv ht l,
    A.meetMap_sub x hv hn r] at g
  refine g.trans ?_
  simp only [Fiber.Tube.extension,map_sum,map_smul,← extendH_pullH,fun j => hz j hn]
  rfl

theorem meet_hol {V : Set ((G₀).total.pt (G₀).s)} {z : ℂ} (h : A.Meets x V z) (w) :
    HolAt (A.meetMap x h) w :=
  regAt_subtype.mpr (regAt_subtype.mpr ((A.through.regAt_pt _).comp regAt_subtype_val))

#print axioms tube_columns_along
#print axioms meet_hol
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
