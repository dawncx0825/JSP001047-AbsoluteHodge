module
public import Bridge.K1RimVolumes

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT VolumeComparison
open Filter Topology
open scoped unitInterval Matrix.Norms.L2Operator
attribute [local instance] gate_primed
variable {F : ThermalInput} {X : Safe F.C.mood} {D : Console F X}
    {b : PairedAnnuli} (v : D.Valid b)


def gridPoint (p : ℕ) (δ : ℝ) (r : Bool) (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) (t : I) :=
  run ((v.polished r).eval z hz)
    (mesh p δ (hallO F.C X) (D.input r).x t)

def gridVolume (p : ℕ) (δ : ℝ) (r : Bool) (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell)
    (t : I) (a : ℝ) :=
  vol (shift (gridPoint v p δ (!r) z hz t) (-a) ⊔ gridPoint v p δ r z hz t)

theorem join_close {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ (r : Bool) (z : F.ι → ℂ) (hz : ∀ i, z i ∈ b.shell) (t : I) (a : ℝ),
      |gridVolume v p (ε/3) r z hz t a - call (v.value r z hz t) (v.value (!r) z hz t) a| < 2*ε := by
  have fine : ∀ᶠ p : ℕ in atTop, ∀ r : Bool, ∀ t : I,
      dist (mesh p (ε/3) (hallO F.C X) (D.input r).x t)
        (chord (hallO F.C X) (D.input r).x t) < ε :=
    eventually_all.mpr fun r => fine_mesh _ _ he
  filter_upwards [fine] with p hp r z hz t a
  rw [call_eq_gap,gap,rim_volume,sub_zero,gridVolume]
  refine (abs_vol_sub_vol ..).trans_lt ((dist_sup_le ..).trans_lt ?_)
  rw [dist_shift,gridPoint,gridPoint,Console.Valid.value,Console.Valid.value,dist_run,dist_run,two_mul]
  exact add_lt_add (hp (!r) t) (hp r t)
#print axioms join_close
end AbsoluteHodge.Bridge.K1
