module
public import Bridge.PathMoving
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 2000000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk Disk.Projection MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt Polynomial Puiseux
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

variable (U : Set ((ambient M).X.pt ℂ))
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "T₀" => A.Q.T

namespace PencilModel

def ContainsAt (x : (H₀).Mark) :=
  ∀ y : (A.alongFiber x).special, y.val.val ∈ U

def Reaches (x : (H₀).Mark) (z : ℂ) :=
  (C₀).Good x z ∧ portion (Q₀).main (A.through.pt ⁻¹' U) (A.pinOver x z)

theorem near_along (op : IsOpen U) {x : (H₀).Mark} (sub : A.ContainsAt U x) :
    ∀ᶠ t in 𝓝 (x, (0:ℂ)), ∀ z : (family (Y₀)).X.pt ℂ,
      (family (Y₀)).π.pt z = Sp.pt (eval₂RingHom (A.seatAlong t.1).toRingHom t.2) →
      z.support ∈ A.sweep.I.support →
      (cylinderMap M A.F.ψ).pt ((projY (Y₀)).pt z) ∈ U := by
  have := projective (M.baseChange A.F.ψ)
  have cont (a : A.H.A) : Continuous fun v => (A.seatAlong v).toRingHom a :=
    (Sol.continuous_apply ((Q₀).F.ψ (A.sweep.F.ψ a))).comp (H₀).loc.continuous
  refine near_moving (Y := Y₀) (fun v => (A.seatAlong v).toRingHom) cont x A.sweep.I
    ((cylinderMap M A.F.ψ).pt ⁻¹' U) (op.preimage (cylinderMap M A.F.ψ).continuous_pt) ?_
  intro p hp h
  have base : (ambient M).π.pt ((cylinderMap M A.F.ψ).pt p) = (A.alongFiber x).s := by
    rw [(cylinder_square M A.F.ψ).pt_comm,hp,A.seatAlong_base]
  refine sub ⟨⟨_,base⟩,?_⟩
  rw [Fiber.special_eq]
  change ((cylinderMap M A.F.ψ).pt p).support ∉ range (enter M).hom
  rw [support_pt,← A.support]
  exact h

theorem uniform_pow {P : Type} [TopologicalSpace P] {x : P} {n : ℕ}
    (nz : n ≠ 0) (r : P → ℝ) (cont : Continuous r) (pos : 0 < r x)
    {G : P × ℂ → Prop} (h : ∀ᶠ y in 𝓝 (x,(0:ℂ)), G y) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ v in 𝓝 x, ∀ z ∈ sector R, ‖Puiseux.q z‖ < r v ∧ G (v,(Puiseux.q z)^n) := by
  unfold Filter.Eventually at h
  rw [nhds_prod_eq,mem_prod_iff] at h
  obtain ⟨B,hB,D,hD,ok⟩ := h
  have pw : Tendsto (fun t : ℂ => t^n) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow nz] using (show Tendsto (fun t : ℂ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow n
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp (pw.eventually_mem hD)
  obtain ⟨d,hd,lt⟩ := exists_between pos
  refine ⟨min ε d,lt_min hε hd,?_⟩
  filter_upwards [hB,(cont.tendsto x).eventually (lt_mem_nhds lt)] with v hv hv' z hz
  have hh := lt_min_iff.mp (show ‖Puiseux.q z‖ < min ε d from hz)
  refine ⟨lt_trans hh.2 hv',ok ?_⟩
  exact ⟨hv,hsmall (show Puiseux.q z ∈ Metric.ball (0:ℂ) ε by
    rw [Metric.mem_ball,dist_zero_right];exact hh.1)⟩

theorem covered_along (op : IsOpen U) {x : (H₀).Mark} (sub : A.ContainsAt U x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ v in 𝓝 x, ∀ z ∈ sector r, A.Reaches U v z := by
  obtain ⟨r,p,g⟩ := uniform_pow (x := x) (Q₀).nz ((C₀).r ∘ (H₀).loc)
    ((C₀).continuous_r.comp (H₀).loc.continuous)
    ((C₀).r_pos (Q₀).cusp ((H₀).loc x)) (A.near_along U op (x := x) sub)
  refine ⟨r,p,?_⟩
  filter_upwards [g] with v hv z hz
  have good : (C₀).Good v z := (hv z hz).1
  refine ⟨good,A.inside_moving U v (x := (C₀).W.loc ((T₀).atZ v z)) ((T₀).base _ _ good) ?_⟩
  rw [(T₀).w _ _ good]
  exact (hv z hz).2

#print axioms covered_along
end PencilModel
end AbsoluteHodge.Bridge.Affine.Pencil
