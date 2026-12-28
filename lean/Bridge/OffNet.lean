module
public import Bridge.OffSeat
public import Bridge.OffCorner

/-! The actual defining section is exponentially small in every local frame
on the limiting support, uniformly for a convergent net of moving points. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk.Shore
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x
local notation "Y₀" => ambient (M.baseChange A.F.ψ)

variable [CManifold ((A.alongFiber x).X.pt (A.alongFiber x).s)]
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    (L : Fiber.Mask (A.alongFiber x))
    (P : LogPole ((A.alongFiber x).X.pt (A.alongFiber x).s))
    (hp : ∀ x', P.r x' = 0 ↔ x' ∈ (A.alongFiber x).bdry)

include hp in
theorem ray_net (k : ℤ) {J : Type} (l : Filter J) [l.NeBot] (t : J → ℝ)
    (d : ∀ j, A.ray x (t j)) (w : (family (Y₀)).X.pt ℂ)
    (hw : (family (Y₀)).π.pt w = A.curvePoint x 0)
    (ht : Tendsto t l atTop)
    (h : Tendsto (fun j => A.rayLift x (t j) (d j)) l (𝓝 w)) :
    ∀ᶠ j in l, A.seatBack x (A.raySeat x (t j) (d j)) ∉ L.U →
      P.r ((F₀).down.an (F₀).s (A.seatBack x (A.raySeat x (t j) (d j)))) ≤ t j ^ k := by
  let y : A.seatSpace x := ⟨(projY (Y₀)).pt w,A.seat_base x hw⟩
  obtain ⟨v,C,pc,reg,bnd⟩ := Off.frame_estimate (Y₀) A.j.section_w A.j.section_g
    A.regular A.free w
  obtain ⟨f,hf,hs,hv⟩ := A.frame_function x y v reg
  have hy : Tendsto (fun j => A.raySeat x (t j) (d j)) l (𝓝 y) :=
    tendsto_subtype_rng.mpr (((projY (Y₀)).continuous_pt.tendsto w).comp h)
  have hρ := ((A.seatBack x).continuous.tendsto y).comp hy
  refine L.rate P hp hf hs hρ ht A.Q.nz pc ?_ k
  filter_upwards [h.eventually bnd] with j hj
  have step := hj (A.liftMoving_zero x (d j).val)
  rw [A.seat_time x (A.ray_base x (t j) (d j))] at step
  rw [Function.comp_apply,hv]
  exact step

#print axioms ray_net
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
