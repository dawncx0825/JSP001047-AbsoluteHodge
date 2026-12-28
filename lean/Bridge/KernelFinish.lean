module
public import Bridge.KernelLog
public import Bridge.KernelFlat
public import Bridge.KernelInjective
public import Bridge.KernelModel
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData
set_option maxHeartbeats 1100000
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk MumfordTate.M Betti Curves Cell Matrix Topology Scheme.pt Polynomial Puiseux

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
local notation "S₀" => overMark M W.zero
local notation "Y₀" => ambient (M.baseChange A.F.ψ)
local notation "s₀" => A.H.a.toRingHom
local notation "I₀" => A.sweep.I
local notation "Q₀" => A.Q
local notation "C₀" => A.Q.C
local notation "H₀" => A.Q.H
local notation "T₀" => A.Q.T
open Disk.Layers.Front
variable (N : Disk.Nearby.Extension (overMark (W := W) M W.zero).special M.d)

/-- One actually computed tube specialization is injective. -/
theorem some_injective (G : Decorated A) {r : ℝ} (pos : 0 < r)
    (small : r ≤ (C₀).r ((H₀).loc (H₀).zero))
    (hd : ∀ z ∈ sector r, portion (Q₀).main (tubeDomain A N) ((C₀).W.loc ((T₀).atZ (H₀).zero z))) :
    ∃ z, ∃ hz : z ∈ sector r,
      Function.Injective (specializeAt A N (x := (T₀).atZ (H₀).zero z) (hd z hz)) := by
  obtain ⟨U,hu,v,hv⟩ := tunnel A N
  let V := U ∩ Metric.ball (0:ℂ) (r^(Q₀).r)
  have openV : V ∈ 𝓝 (0:ℂ) := inter_mem hu (Metric.ball_mem_nhds _ (pow_pos pos _))
  obtain ⟨t,ht,nt,zero⟩ := decorated_reads A G V openV
  have h₀ : (0:ℂ) ∈ V := mem_of_mem_nhds openV
  have lt : ‖t‖ < r^(Q₀).r := by simpa only [Metric.mem_ball,dist_zero_right] using ht.2
  obtain ⟨z,hz,pow⟩ := lift_root pos (Q₀).nz nt lt
  have good : (C₀).Good (H₀).zero z := lt_of_lt_of_le hz small
  let m : C(placeOver A V,placeOver A U) := Betti.Support.inc
    (show placeOver A V ⊆ placeOver A U from by
      intro x hx
      obtain ⟨h,z,b,e⟩ := hx
      exact ⟨h,z,b.1,e⟩)
  refine ⟨z,hz,inj_at A N (x := (T₀).atZ (H₀).zero z) (hd z hz)
    (((T₀).base _ _ good).trans (H₀).loc_zero) ?_ ht h₀ (v.comp m)
    (fun x => hv (m x)) (zero ht h₀)⟩
  rw [(T₀).w _ _ good,pow]

/-- The result holds at every sufficiently near tangential parameter,
for the same tube extension and the same marked restriction as the
arithmetic and limit comparisons. -/
theorem injective_near (G : Decorated A) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ sector r,
      ∃ hx : portion (Q₀).main (tubeDomain A N) ((C₀).W.loc ((T₀).atZ (H₀).zero z)),
        NearSpecial A (specializeAt A N (x := (T₀).atZ (H₀).zero z) hx) z ∧
        Function.Injective (specializeAt A N (x := (T₀).atZ (H₀).zero z) hx) := by
  obtain ⟨r,pos,small,hd⟩ := covered A N
  obtain ⟨w,hw,inj⟩ := some_injective A N G pos small hd
  refine ⟨r,pos,fun z hz => ?_⟩
  have good : (C₀).Good (H₀).zero z := lt_of_lt_of_le hz small
  refine ⟨hd z hz,⟨good,specialize_ambient A N (x := (T₀).atZ (H₀).zero z) (hd z hz)
    (((T₀).base _ _ good).trans (H₀).loc_zero),specialize_fixed A N pos small hd hz⟩,?_⟩
  rw [same A N pos small hd hz hw]
  exact inj

theorem remaining_zero (G : Decorated A) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ sector r,
      ∃ hx : portion (Q₀).main (tubeDomain A N) ((C₀).W.loc ((T₀).atZ (H₀).zero z)),
        let sp := specializeAt A N (x := (T₀).atZ (H₀).zero z) hx
        NearSpecial A sp z ∧
          LinearMap.ker sp ≤ LinearMap.range (pullH ℚ (subVal (S₀).special) M.d) := by
  obtain ⟨r,pos,near⟩ := injective_near A N G
  refine ⟨r,pos,fun z hz => ?_⟩
  obtain ⟨hx,h,inj⟩ := near z hz
  exact ⟨hx,h,(LinearMap.ker_eq_bot.mpr inj).le.trans bot_le⟩

#print axioms some_injective
#print axioms injective_near
#print axioms remaining_zero
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
