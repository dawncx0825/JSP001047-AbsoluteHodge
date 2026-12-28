module
public import Bridge.HodgeFlow
import OAI.NumberTheory.Transcendence.IteratedPeriods.OpposedFiltrationDegree
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags

/-! Hodge symmetry computes the exact constant in the wide-band
length formula for an arbitrary weight-adapted mixed system. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Groups Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP ArithmeticOrbits
open IteratedPeriods.Monodromy
attribute [local instance] binary
variable {m : Type} [Fintype m] [DecidableEq m] {w : m → ℤ}

theorem weight_degree {M : MHS m} (a : AdaptedWeight M w) :
    2 * ht M.F = ∑ j, w j := by
  obtain ⟨j,hj⟩ := M.opposed.topW
  have h := degree_eq_two_mul_hodgeNumber M j
  rw [hj] at h
  have eq : reverseFiltration (std (R := ℂ) (-w)) = M.W := by
    funext i
    change std (-w) (-i) = _
    rw [← a,neg_neg]
  have aux := hodgeNumber_eq_neg_degree (std (R := ℂ) (-w)) ⊤
  rw [eq,h] at aux
  have s : Shows (std (R := ℂ) (-w)) (-w) 1 := ⟨isUnit_one, by simp [push_one]⟩
  change ht (std (R := ℂ) (-w)) = -(2 * ht M.F) at aux
  rw [s.ht] at aux
  simpa using (congrArg Neg.neg aux).symm

variable {W : Hall} {X : HodgeSystem 2 W m} {S : Scale ℕ}
    {Z : Type} {br : ℕ → MarkedOrbitBranch W Z} {N : ℕ}
    {k : LogScale S.U} {i : Z} [Arena.Facts]
    (x : X.Integral) (p : ∀ j, Pick (br j).leaf i) (z : ℕ → ℂ)

theorem flow_zero (L : GL m ℤ) (a : AdaptedWeight (X.fiber W.zero) w) (hx : X.Horizontal)
    (cl : MarkedOrbitBranch.Clusters S.U br) (fx : (weightScreen X x w).Fits N)
    (t : Tint S k N) :
    t.L.form (flowPack S X w L (fun j => (br j).plays (p j)) z) = 0 := by
  let s := fun j => (br j).plays (p j)
  let F := fun j => (X.fiber (s j)).F
  have hs := close_picks p cl
  have fit : ∀ᶠ j in S.U, Fits N (F j) :=
    hs.eventually (fx.mono fun _ h => h.1)
  have wt := hs.eventually (hx.hodgeConvergence W.zero).wt
  obtain ⟨j,hj,eq⟩ := ((ht_fuse fit).and wt).exists
  have aj : AdaptedWeight (X.fiber (s j)) w := by
    intro i
    rw [eq]
    exact a i
  have deg : 2 * ht (fuse S.U F) = ∑ i, w i := hj ▸ weight_degree aj
  have deg' : 2 * (ht (fuse S.U F) : ℝ) = ∑ i, (w i : ℝ) := by exact_mod_cast deg
  let g := variationExp S.U z (generator L)
  have he : ht (push g.val (fuse S.U F)) = ht (fuse S.U F) :=
    ht_push g.isUnit (fuse_fits fit).finite
  change t.L.form (Pack.one w (push g.val (fuse S.U F))) = 0
  simp only [Lamp.form,Pack.one,he,← deg']
  ring

#print axioms weight_degree
#print axioms flow_zero
end AbsoluteHodge.Bridge.OrbitFrame
