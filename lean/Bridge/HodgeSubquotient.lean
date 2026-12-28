module
public import Bridge.HodgeSymmetry
public import Bridge.WeightedResidue

/-! Local transfer of the two extremal band identities through a rational
subquotient on which inertia is trivial. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open OAI.NumberTheory.Transcendence Groups Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP ArithmeticOrbits
attribute [local instance] binary
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {X : HodgeSystem 2 W m} {Y : HodgeSystem 2 W n}
    {w : m → ℤ} {v : n → ℤ} {L : GL m ℤ} {R : GL n ℤ}
    {S : Scale ℕ} {Z : Type} {br : ℕ → MarkedOrbitBranch W Z}
    {N : ℕ} {k : LogScale S.U} {i : Z} [FullBand.Lens] [FullBand.Nesting]
    (x : X.Integral) (y : Y.Integral)
    (p : ∀ j, Pick (br j).leaf i) (z : ℕ → ℂ)
    (t : Tint S k N)
local notation "rat" => Int.castRingHom ℚ

set_option maxHeartbeats 1200000 in
theorem flow_subquotient {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : HodgeSystem 2 W ι} {u : ι → ℤ} (b : V.Integral)
    (ax : AdaptedWeight (X.fiber W.zero) w)
    (ay : AdaptedWeight (Y.fiber W.zero) v)
    (av : AdaptedWeight (V.fiber W.zero) u)
    (f : X.Map Y) (q : X.Map V) (hf : f.Mono) (hq : q.Epi)
    (hy : Y.Horizontal) (r : Lowering R v)
    (wind : f.β * L.val.map rat = R.val.map rat * f.β)
    (kill : q.β * L.val.map rat = q.β)
    (tr : S.Trace k) (cl : MarkedOrbitBranch.Clusters S.U br)
    (fx : (weightScreen X x w).Fits N) (fy : (weightScreen Y y v).Fits N)
    (fv : (weightScreen V b u).Fits N)
    (st : Standard (t.L.state (flowPack S Y v R (fun j => (br j).plays (p j)) z))) :
    Standard (t.L.state ((weightScreen V b u).score S br p).diag) := by
  have l := lowering_sub ax ay f r hf wind
  have hx := hy.mono hf
  have hv := hx.epi hq
  obtain ⟨A,c,hc,eq,iA⟩ := flow_arrow x y p z ax ay f hx hy l r wind cl k
  have left : ∃ g : Matrix m n ℚ, g * A.map rat = 1 := by
    rw [eq]
    exact minj_iff_leftInverse.mp (mono_scale f hc hf)
  have mid := rational_sub t tr A (flow_valid x p z L cl fx)
    (flow_valid y p z R cl fy) iA left (flow_zero x p z L ax hx cl fx t) st
  have stationary_wind : q.β * L.val.map rat =
      (1 : GL ι ℤ).val.map rat * q.β := by simpa using kill
  obtain ⟨B,d,hd,eq',pB⟩ := flow_arrow x b p z ax av q hx hv l (stationary u)
    stationary_wind cl k
  have right : ∃ g : Matrix m ι ℚ, B.map rat * g = 1 := by
    rw [eq']
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mp (epi_scale q hd hq)
  have out := rational_quot t tr B (flow_valid x p z L cl fx)
    (flow_valid b p z 1 cl fv) pB right (flow_zero b p z 1 av hv cl fv t) mid
  unfold flowPack at out
  rw [stationary_exp,Units.val_one,push_one] at out
  exact out

#print axioms flow_subquotient
end AbsoluteHodge.Bridge.OrbitFrame
