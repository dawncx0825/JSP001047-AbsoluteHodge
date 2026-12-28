module
public import Bridge.PathColumns
public import Bridge.KernelFlat

/-! At the original marking the trace normalization is one.
Use the actual marked specialization on any sufficiently small sector. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Layers.Front Puiseux
set_option maxHeartbeats 1500000
attribute [local instance] AnRegular.assembled Poincare.assembled StiffGeometry.assembled

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (b : Marking W I (Cell.single M.U) M.d)
    (pc : PathConnectedSpace (M.U.pt (W.seat (W.loc W.zero))))
local notation "H₀" => A.Q.H
local notation "S₀" => overMark M W.zero
local notation "J₀" => comap Complex.im atTop

theorem sends_at_zero (j : I) (v : Fin A.Q.rank → ℚ) (x : W.Mark)
    (h : A.route.lift (H₀).zero = x)
    (N : Nearby.Extension (overMark M x).special M.d)
    (g : ∀ᶠ z in J₀, ∀ f : C(A.moving (H₀).zero z,N.U),
      (∀ y, (f y).val.val = A.through.pt y.val) →
      readFiber A.Q.m (A.pen z) v =
        pullH ℚ f M.d (N.map (columns M b rfl x (Pi.single j 1)))) :
    A.Sends (H₀).zero (A.entry b (H₀).zero j) v := by
  subst x
  refine ⟨N.U,N.op,N.sub,_,N.back (columns M b rfl _ (Pi.single j 1)),?_⟩
  unfold Gives
  filter_upwards [g] with z hz k
  exact hz _ (A.meetMap_val (H₀).zero k)

abbrev origin (sp : Before (i := (M.d : ℤ)) A) (j : I) :=
  (unitCopy _).symm (sp (columns M b rfl W.zero (Pi.single j 1)))

variable (N : Nearby.Extension (overMark (W := W) M W.zero).special M.d)
    {r : ℝ} (pos : 0 < r) (small : r ≤ A.Q.C.r (A.Q.H.loc A.Q.H.zero))
    (hd : ∀ z ∈ sector r, portion A.Q.main (tubeDomain A N) (A.pin z))
    {z : ℂ} (hz : z ∈ sector r)

include pos small in
theorem initial :
    A.SendsAll b (A.origin b (specializeAt A N (x := A.pen z) (hd z hz))) (H₀).zero := by
  refine ⟨1,one_ne_zero,fun j => ?_⟩
  rw [one_smul]
  refine A.sends_at_zero b j _ W.zero A.pointed N ?_
  filter_upwards [near_sector pos] with w hw f ef
  have eq : f = (inTube A N).comp (toPortion (hd w hw)) := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    apply Subtype.ext
    exact (ef y).trans (toPortion (hd w hw) y).property.choose_spec.symm
  rw [eq,Kernel.same A N pos small hd hz hw]
  simp only [origin,specializeAt,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,pullH_comp_apply]

include pc pos small in
theorem sends_everywhere (x : (H₀).Mark) :
    A.SendsAll b (A.origin b (specializeAt A N (x := A.pen z) (hd z hz))) x :=
  A.all_columns b pc _ (A.initial b N pos small hd hz) x

#print axioms initial
#print axioms sends_everywhere
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
