module
public import Bridge.OffExpRate
public import Bridge.OffNet

/-! A variable exponent, eventually smaller than each fixed positive
local exponent along a converging net. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Fiber
open AlgebraicGeometry CategoryTheory ProjectiveLine Set Filter Topology
open OAI.NumberTheory.Transcendence Geo Analytic Form
open Disk.Shore
set_option maxHeartbeats 1800000
variable {A : Type} [CommRing A] {F : Fiber A} (M : F.Mask)

variable [CManifold (F.X.pt F.s)] [CManifold (F.total.pt F.s)]
    (P : LogPole (F.X.pt F.s)) (hp : ∀ x, P.r x = 0 ↔ x ∈ F.bdry)
    {J : Type} {l : Filter J} [l.NeBot] {t : J → ℝ} {r : ℕ} {C : ℝ}
include hp in
theorem Mask.exp_rate {x : F.total.pt F.s} {f : F.total.pt F.s → ℂ}
    (hf : HolAt f x) (hs : ∀ y, f y = 0 → y ∈ F.special)
    {ρ : J → F.total.pt F.s} (hρ : Tendsto ρ l (𝓝 x)) (ht : Tendsto t l atTop)
    (hr : r ≠ 0) (pc : 0 < C)
    (bound : ∀ᶠ j in l, ‖f (ρ j)‖ ≤ ‖Off.clock r (t j)‖ * C) {c : J → ℝ} (hc : Tendsto c l (𝓝 0)) :
    ∀ᶠ j in l, ρ j ∉ M.U → P.r (F.down.an F.s (ρ j)) ≤ Real.exp (-c j * t j) := by
  by_cases hx : x ∈ M.U
  · exact (hρ.eventually (M.op.eventually_mem hx)).mono fun j h e => False.elim (e h)
  let g : F.total.pt F.s → ℂ := fun y => P.r (F.down.an F.s y)
  have hg : SmoothAt g x := (P.sm _).comp (smoothAtAn F.s F.down x)
  have zero : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 := by
    filter_upwards [M.vertical hx] with y hy h
    exact Complex.ofReal_eq_zero.mpr ((hp _).mpr (hy (hs y h)))
  filter_upwards [Off.exponential hf hg zero hρ ht hr pc bound hc] with j hj _
  exact (Complex.re_le_norm (g (ρ j))).trans hj

#print axioms Mask.exp_rate
end AbsoluteHodge.Bridge.Affine.Pencil.Fiber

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
theorem exp_net {J : Type} (l : Filter J) [l.NeBot] (t : J → ℝ)
    (d : ∀ j, A.ray x (t j)) (w : (family (Y₀)).X.pt ℂ)
    (hw : (family (Y₀)).π.pt w = A.curvePoint x 0)
    (ht : Tendsto t l atTop)
    (h : Tendsto (fun j => A.rayLift x (t j) (d j)) l (𝓝 w))
    {c : J → ℝ} (hc : Tendsto c l (𝓝 0)) :
    ∀ᶠ j in l, A.seatBack x (A.raySeat x (t j) (d j)) ∉ L.U →
      P.r ((F₀).down.an (F₀).s (A.seatBack x (A.raySeat x (t j) (d j)))) ≤ Real.exp (-c j * t j) := by
  let y : A.seatSpace x := ⟨(projY (Y₀)).pt w,A.seat_base x hw⟩
  obtain ⟨v,C,pc,reg,bnd⟩ := Off.frame_estimate (Y₀) A.j.section_w A.j.section_g
    A.regular A.free w
  obtain ⟨f,hf,hs,hv⟩ := A.frame_function x y v reg
  have hy : Tendsto (fun j => A.raySeat x (t j) (d j)) l (𝓝 y) :=
    tendsto_subtype_rng.mpr (((projY (Y₀)).continuous_pt.tendsto w).comp h)
  have hρ := ((A.seatBack x).continuous.tendsto y).comp hy
  refine L.exp_rate P hp hf hs hρ ht A.Q.nz pc ?_ hc
  filter_upwards [h.eventually bnd] with j hj
  have step := hj (A.liftMoving_zero x (d j).val)
  rw [A.seat_time x (A.ray_base x (t j) (d j))] at step
  rw [Function.comp_apply,hv]
  exact step

#print axioms exp_net
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
