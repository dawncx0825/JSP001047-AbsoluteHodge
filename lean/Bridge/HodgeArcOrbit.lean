module
public import Bridge.HodgeArc

/-! H.1(3) at the actual straight arc, transported by the controlled
nilpotent approximation at every admissible splitting exponent. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology Device
open OrbitFrame ArithmeticOrbits K1
attribute [local instance] binary FullBand.Core.holds
variable {W : Hall} {J Z : Type} [Fintype J] [DecidableEq J]
    {S : Scale ℕ} {k : LogScale S.U} {C α hi : ℝ} {N : ℕ}
    {b : ℕ → MarkedOrbitBranch W Z} (L : J → LineSource W)
local notation "d" => packetHours (blocks L) (family L) b

set_option maxHeartbeats 1500000 in
theorem orbit_standard (j : J) {T : (L j).C.TangentialMarking}
    {U : HodgeSystem 2 W (L j).I} (h : T.Tuning 0 (L j).V U)
    {w : (L j).I → ℤ} (aw : AdaptedWeight (U.fiber W.zero) w)
    (tr : S.Trace k) (hc : 0 < C) (env : KEnv k (d) (charts L) N α)
    (cl : MarkedOrbitBranch.Clusters S.U b)
    {u : Ultrafilter ℕ} {free : (u : Filter ℕ) ≤ atTop}
    {G : Choices (d) u → ∀ z, ChartGrid (d) k N z}
    (gr : Grids free env.big G) (m : Choices (d) u) (z : Z)
    {β : ℝ} (inside : β ∈ Set.Ioo (0:ℝ) 1)
    (safe : β ∉ ((G m z).device (charts L) hi).bad)
    (speed : ((G m z).device (charts L) hi).c < C) (θ : ℕ → ℝ) :
    let t := ((G m z).device (charts L) hi).tint inside safe
    let X := fun i => (b i).plays ((G m z).pick i)
    Standard (t.L.state (.one w (orbitFlag (S := S) T U k C X θ))) := by
  intro t X
  have conv : Tendsto X S.U (𝓝 W.zero) :=
    fun _ a => (cl _ a).mono fun i hi => hi ((G m z).pick i)
  let y := fun i => shoreMark (s := L j) T (X i) (sectorW (C*k.height i) (θ i))
  have loc : ∀ᶠ i in S.U, ((d) i).At ((G m z).pick i) j 0
      (q (sectorW (C*k.height i) (θ i))) (y i) := by
    filter_upwards [shore_good (s := L j) k C hc X conv θ] with i a
    have eq : y i = _ := shoreMark_eq (T := T) a
    rw [eq]
    exact (strip_send L (b i) j T h.reach ((G m z).pick i) 0 _ a).1
  have temp := (control k h hc (orbit_total h aw) (adapted_column aw)).frames hc X conv θ
  have st := straight_standard (.inl rfl) tr gr (charts L) env.plays m z j env.spread hc
    θ y loc w temp inside safe
  have e := orbit_fits_state h hc conv θ (env.plays j) w t speed
  have eq : fuse S.U ((L j).chart.F ∘ y) = _ :=
    shore_flag (s := L j) (T := T) (k := k) hc X conv θ
  rw [e.2]
  unfold ray
  rw [← eq]
  exact st

#print axioms orbit_standard
end AbsoluteHodge.Bridge.Disk.LineSource
