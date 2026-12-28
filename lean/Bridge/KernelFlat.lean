module
public import Bridge.KernelTunnel
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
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

theorem same {r : ℝ} (pos : 0 < r)
    (small : r ≤ (C₀).r ((H₀).loc (H₀).zero))
    (hd : ∀ z ∈ sector r, portion (Q₀).main (tubeDomain A N) ((C₀).W.loc ((T₀).atZ (H₀).zero z)))
    {z w : ℂ} (hz : z ∈ sector r) (hw : w ∈ sector r) :
    specializeAt A N (x := (T₀).atZ (H₀).zero z) (hd z hz) =
      specializeAt A N (x := (T₀).atZ (H₀).zero w) (hd w hw) := by
  let := BettiMarkingLaws.holds
  have h := BettiMarkingLaws.solid (Q₀).admissible.2
  have ok (x : sector r) : (C₀).Good (H₀).zero x.val := lt_of_lt_of_le x.property small
  have := sector_simplyConnected pos
  let γ := PathConnectedSpace.somePath (⟨z,hz⟩ : sector r) (⟨w,hw⟩ : sector r)
  let f : C(↥(sector r),(C₀).sky) := ⟨fun y => ⟨((H₀).zero,y.val),ok y⟩,by fun_prop⟩
  let p := γ.map ((T₀).onSky.comp f).continuous
  refine LinearMap.ext fun y => ?_
  let u := pullH ℚ (inTube A N) M.d (N.map y)
  obtain ⟨v,hv⟩ := portion_path (Q₀).m h p.toContinuousMap (fun t => hd _ (γ t).property) u
  have ev (t : unitInterval) (x : (C₀).W.Mark) (e : p t = x)
      (h₁ : portion (Q₀).main (tubeDomain A N) ((C₀).W.loc x)) :
      readFiber (Q₀).m x v = pullH ℚ (toPortion h₁) M.d u := by subst x;exact hv t
  have left := ev 0 ((T₀).atZ (H₀).zero z) p.source (hd z hz)
  have right := ev 1 ((T₀).atZ (H₀).zero w) p.target (hd w hw)
  simp only [specializeAt,LinearMap.comp_apply,LinearEquiv.coe_coe]
  unfold u at left right
  rw [← left,← right,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

#print axioms same
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
