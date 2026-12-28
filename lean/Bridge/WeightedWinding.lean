module
public import Bridge.WeightedSystem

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

theorem mono_scale (f : X.Map Y) {d : ℚ} (hd : d ≠ 0)
    (hf : f.Mono) : (d • f).Mono := by
  intro a b eq
  change (d • f.β) *ᵥ a = (d • f.β) *ᵥ b at eq
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at eq
  exact hf (smul_right_injective _ hd eq)

theorem epi_scale (f : X.Map Y) {d : ℚ} (hd : d ≠ 0)
    (hf : f.Epi) : (d • f).Epi := by
  intro a
  obtain ⟨v,hv⟩ := hf (d⁻¹ • a)
  refine ⟨v,?_⟩
  change (d • f.β) *ᵥ v = a
  rw [Matrix.smul_mulVec,hv,smul_inv_smul₀ hd]


variable {L : GL m ℤ} {R : GL n ℤ}

include e in
theorem clear_winding (h : f.β * (L.val.map rat) = (R.val.map rat) * f.β) :
    A * L.val = R.val * A := by
  apply Matrix.map_injective (show Function.Injective rat from Int.cast_injective)
  change (A * L.val).map rat = (R.val * A).map rat
  rw [Matrix.map_mul,Matrix.map_mul,e,h]

variable {S : Scale ℕ} {Z : Type} {br : ℕ → MarkedOrbitBranch W Z}
    {N : ℕ} [FullBand.Core] {k : LogScale S.U}
    {Γ : Type*} {T : Γ → Tint S k N} {P : Palette fun g => (T g).C}
    {i : Γ → Z} (p : ∀ g j, Pick (br j).leaf (i g)) (d : Γ → ℕ → ℤ)
    (hx : X.Horizontal) (hy : Y.Horizontal)

include a b hx hy

theorem sub_wind (hf : f.Mono) (anc : Anchors T P)
    (wind : f.β * L.val.map rat = R.val.map rat * f.β)
    (cl : MarkedOrbitBranch.Clusters S.U br)
    (fx : (weightScreen X x w).Fits N) (fy : (weightScreen Y y v).Fits N)
    (read : Reads T P (fun g => spun R (d g) ((weightScreen Y y v).score S br (p g)))) :
    Reads T P (fun g => spun L (d g) ((weightScreen X x w).score S br (p g))) := by
  obtain ⟨M,c,hc,eq⟩ := system_panel f
  have hw : (c • f).β * L.val.map rat = R.val.map rat * (c • f).β := by
    change (c • f.β) * _ = _ * (c • f.β)
    rw [Matrix.smul_mul,Matrix.mul_smul,wind]
  exact (system_grade x y a b (c • f) eq hx hy).inclusion p d anc (clear_winding (c • f) eq hw)
    (system_retract x y a b (c • f) eq (mono_scale f hc hf)) cl fx fy read

theorem quotient_wind (hf : f.Epi) (anc : Anchors T P)
    (wind : f.β * L.val.map rat = R.val.map rat * f.β)
    (cl : MarkedOrbitBranch.Clusters S.U br)
    (fx : (weightScreen X x w).Fits N) (fy : (weightScreen Y y v).Fits N)
    (read : Reads T P (fun g => spun L (d g) ((weightScreen X x w).score S br (p g)))) :
    Reads T P (fun g => spun R (d g) ((weightScreen Y y v).score S br (p g))) := by
  obtain ⟨M,c,hc,eq⟩ := system_panel f
  have hw : (c • f).β * L.val.map rat = R.val.map rat * (c • f).β := by
    change (c • f.β) * _ = _ * (c • f.β)
    rw [Matrix.smul_mul,Matrix.mul_smul,wind]
  exact (system_grade x y a b (c • f) eq hx hy).projection p d anc (clear_winding (c • f) eq hw)
    (system_section x y a b (c • f) eq (epi_scale f hc hf)) cl fx fy read

end AbsoluteHodge.Bridge.OrbitFrame
