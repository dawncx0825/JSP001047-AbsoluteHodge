module
public import Bridge.ScreenPPOrbitResidue
public import Bridge.ScreenPPStationary

/-! The stationary quotient propagates from all boundary rotations to the common center. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology Device
open OrbitFrame ArithmeticOrbits K1 SurfaceEnergy
attribute [local instance] binary FullBand.Core.holds
variable {W : Hall} {J Z : Type} [Fintype J] [DecidableEq J]
    {S : Scale ℕ} {k : LogScale S.U} {C α lo hi : ℝ} {N : ℕ}
    {l : Ultrafilter ℕ} {b : ℕ → MarkedOrbitBranch W Z} (L : J → LineSource W)
    [DiskErrorBound.{0,1}] [StateCosts] [Vec.Meter] [Vec.Density]
    (G : Choices (packetHours (blocks L) (family L) b) l → ∀ z, ChartGrid (packetHours (blocks L) (family L) b) k N z)
    (j : J) {T : (L j).C.TangentialMarking} {U : HodgeSystem 2 W (L j).I}
    {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {X : HodgeSystem 2 W m} {Y : HodgeSystem 2 W n}
    {w : (L j).I → ℤ} {v : m → ℤ} {u : n → ℤ} {I : GL m ℤ}
local notation "rat" => Int.castRingHom ℚ

set_option maxHeartbeats 1200000 in
theorem residue_center
    (h : T.Tuning 0 (L j).V U) (hu : U.Horizontal)
    (a : U.Integral) (x : X.Integral) (y : Y.Integral)
    (aw : AdaptedWeight (U.fiber W.zero) w) (ax : AdaptedWeight (X.fiber W.zero) v)
    (ay : AdaptedWeight (Y.fiber W.zero) u) (total : ∑ i, w i = 0)
    (f : X.Map U) (q : X.Map Y) (hf : f.Mono) (hq : q.Epi)
    (wind : f.β * I.val.map rat = (inertiaZ T).val.map rat * f.β)
    (kill : q.β * I.val.map rat = q.β)
    (fa : (weightScreen U a w).Fits N) (fx : (weightScreen X x v).Fits N)
    (fy : (weightScreen Y y u).Fits N)
    (tr : S.Trace k) (hc : 0 < C) (hl : 0 < lo)
    (env : KEnv k (packetHours (blocks L) (family L) b) (charts L) N α)
    (cl : MarkedOrbitBranch.Clusters S.U b)
    (speed : ∀ w : World (ChartGrid.devices (charts L) G hi) lo, w.tint.c < C)
    (moves : ∀ m z, Vec.Matches (G m z).gauge) :
    AtCenter (ChartGrid.devices (charts L) G hi) lo C (fun _ p => (weightScreen Y y u).score S b p) := by
  have e := residue_border L G j h hu a x y aw ax ay total f q hf hq wind kill
    fa fx fy tr hc hl env cl speed
  exact fixed_center tr cl fy (Moves.system ((hu.mono hf).epi hq)) moves e

end AbsoluteHodge.Bridge.Disk.LineSource
