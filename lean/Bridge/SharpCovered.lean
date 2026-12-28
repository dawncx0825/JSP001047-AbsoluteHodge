module
public import Bridge.SharpTube
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 520000

open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix
open Topology
open Scheme.pt Polynomial Puiseux
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H

variable {i : ℤ} (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special i)
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "T₀" => A.Q.T

theorem inside {x : (C₀).W.Pt} (hx : (C₀).baseHom.pt x = (H₀).a)
    (small : ∀ z : (family (Y₀)).X.pt ℂ,
      (family (Y₀)).π.pt z = Sp.pt (eval₂RingHom A.H.a.toRingHom ((x (C₀).w)^(Q₀).r)) →
      z.support ∈ A.sweep.I.support →
      ∃ v : N.U, v.val.val = (cylinderMap M A.F.ψ).pt ((projY (Y₀)).pt z)) :
    portion (Q₀).main (tubeDomain A N) x := by
  intro y
  let z := (Q₀).arrow.hom.pt y.val
  have hz : (Q₀).host.π.pt z = (C₀).W.seat x := ((Q₀).arrow.an _ y).property
  have eq : (family (Y₀)).π.pt ((Q₀).toFamily.hom.pt z) =
      Sp.pt (eval₂RingHom A.H.a.toRingHom ((x (C₀).w)^(Q₀).r)) := by
    rw [(Q₀).toFamily.pb.pt_comm,hz,← (Q₀).clock_read x hx]
    change (Sp.map (Q₀).k.ψ ≫ Sp.map (travel A.sweep.F A.sweep.C)).pt (Sp.pt x.toRingHom) = _
    rw [← Sp.map_comp,Sp.map_pt,Sp.toRingHom_pt]
  have mem : z.support ∈ (Q₀).arrow.hom.ker.support := by
    change z.support ∈ ((Q₀).arrow.hom.ker.support : Set _)
    rw [support_ker]
    apply subset_closure
    rw [show z = (Q₀).arrow.hom.pt y.val from rfl,support_pt]
    exact mem_range_self ..
  rw [(Q₀).ideal,support_comap] at mem
  have hz' : ((Q₀).toFamily.hom.pt z).support ∈ A.sweep.I.support := by
    rw [support_pt]
    exact mem
  obtain ⟨v,hv⟩ := small _ eq hz'
  exact ⟨v,hv⟩

theorem covered :
    ∃ r : ℝ, 0 < r ∧ r ≤ (C₀).r ((H₀).loc (H₀).zero) ∧
      ∀ z ∈ sector r, portion (Q₀).main (tubeDomain A N) ((C₀).W.loc ((T₀).atZ (H₀).zero z)) := by
  have pw : Tendsto (fun t : ℂ => t^(Q₀).r) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (Q₀).nz] using (show Tendsto (fun t : ℂ => t) (𝓝 0) (𝓝 0) from tendsto_id).pow (Q₀).r
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp (pw.eventually (center_near A N))
  have pos := (C₀).r_pos (Q₀).cusp ((H₀).loc (H₀).zero)
  refine ⟨min ε _,lt_min hε pos,min_le_right _ _,?_⟩
  intro z hz
  have h := lt_min_iff.mp (show ‖Puiseux.q z‖ < min ε _ from hz)
  have good : (C₀).Good (H₀).zero z := h.2
  refine inside A N (((T₀).base _ _ good).trans (H₀).loc_zero) ?_
  rw [(T₀).w _ _ good]
  exact sub (show Puiseux.q z ∈ Metric.ball (0:ℂ) ε by rw [Metric.mem_ball,dist_zero_right];exact h.1)

#print axioms inside
#print axioms covered
end AbsoluteHodge.Bridge.Affine.Pencil
