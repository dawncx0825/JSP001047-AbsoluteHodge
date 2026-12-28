module
public import Bridge.WeightedFlow

/-! Obtain all the complex bounds from a morphism of horizontal systems
in integral weight-adapted bases. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Groups Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP
open ArithmeticOrbits
attribute [local instance] binary
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {X : HodgeSystem 2 W m} {Y : HodgeSystem 2 W n} {A : Matrix n m ℤ}

local notation "cx" => Int.castRingHom ℂ
local notation "dy" => Int.castRingHom ℤ_[2]

local notation "rat" => Int.castRingHom ℚ



variable {w : m → ℤ} {v : n → ℤ} (x : X.Integral) (y : Y.Integral)
    (a : AdaptedWeight (X.fiber W.zero) w) (b : AdaptedWeight (Y.fiber W.zero) v)
    (f : X.Map Y) (e : A.map rat = f.β)

variable {L : GL m ℤ} {R : GL n ℤ}
variable {S : Scale ℕ} {Z : Type} {br : ℕ → MarkedOrbitBranch W Z}
    {N : ℕ} [FullBand.Core] {k : LogScale S.U}
    {Γ : Type*} {T : Γ → Tint S k N} {P : Palette fun g => (T g).C}
    {i : Γ → Z} (p : ∀ g j, Pick (br j).leaf (i g)) (d : Γ → ℕ → ℤ)
    (hx : X.Horizontal) (hy : Y.Horizontal)

variable (z : Γ → ℕ → ℂ)

abbrev OrbitScores (S : Scale ℕ) (X : HodgeSystem 2 W m)
    (x : X.Integral) (w : m → ℤ) (L : GL m ℤ) :=
  Shifted S (weightScreen X x w) p L d (fun g => variationExp S.U (z g) (generator L))

omit [FullBand.Core] in
theorem still_score (S : Scale ℕ) :
    OrbitScores p d z S X x w 1 = fun g => (weightScreen X x w).score S br (p g) := by
  funext g
  simp [OrbitScores,Shifted,stationary_exp,unspun,displace,push_one]

include a b hx hy

theorem sub_orbit (l : Lowering L w) (r : Lowering R v)
    (hz : ∀ g, Short k (z g)) (hf : f.Mono) (anc : Anchors T P)
    (wind : f.β * L.val.map rat = R.val.map rat * f.β)
    (cl : MarkedOrbitBranch.Clusters S.U br)
    (fx : (weightScreen X x w).Fits N) (fy : (weightScreen Y y v).Fits N)
    (read : Reads T P (OrbitScores p d z S Y y v R)) :
    Reads T P (OrbitScores p d z S X x w L) := by
  obtain ⟨M,c,hc,eq⟩ := system_panel f
  have hw : (c • f).β * L.val.map rat = R.val.map rat * (c • f).β := by
    change (c • f.β) * _ = _ * (c • f.β)
    rw [Matrix.smul_mul,Matrix.mul_smul,wind]
  exact (system_grade x y a b (c • f) eq hx hy).displaced_sub p d _ _ anc (clear_winding (c • f) eq hw)
    (system_retract x y a b (c • f) eq (mono_scale f hc hf)) cl fx fy
    (fun g => change_bound k l (hz g)) (fun g => change_bound k r (hz g))
    (fun g => exp_commutes l r (clear_winding (c • f) eq hw) _ _) read

theorem quotient_orbit (l : Lowering L w) (r : Lowering R v)
    (hz : ∀ g, Short k (z g)) (hf : f.Epi) (anc : Anchors T P)
    (wind : f.β * L.val.map rat = R.val.map rat * f.β)
    (cl : MarkedOrbitBranch.Clusters S.U br)
    (fx : (weightScreen X x w).Fits N) (fy : (weightScreen Y y v).Fits N)
    (read : Reads T P (OrbitScores p d z S X x w L)) :
    Reads T P (OrbitScores p d z S Y y v R) := by
  obtain ⟨M,c,hc,eq⟩ := system_panel f
  have hw : (c • f).β * L.val.map rat = R.val.map rat * (c • f).β := by
    change (c • f.β) * _ = _ * (c • f.β)
    rw [Matrix.smul_mul,Matrix.mul_smul,wind]
  exact (system_grade x y a b (c • f) eq hx hy).displaced_quot p d _ _ anc (clear_winding (c • f) eq hw)
    (system_section x y a b (c • f) eq (epi_scale f hc hf)) cl fx fy
    (fun g => change_bound k l (hz g)) (fun g => change_bound k r (hz g))
    (fun g => exp_commutes l r (clear_winding (c • f) eq hw) _ _) read

end AbsoluteHodge.Bridge.OrbitFrame
