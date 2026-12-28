module
public import Bridge.ScreenPPOrbitBorder
public import Bridge.WeightedResidue

/-! Identify the analytic orbit calculation with the integral weighted screen, including the exact winding action. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology Device
open OrbitFrame ArithmeticOrbits IteratedPeriods.Monodromy
attribute [local instance] binary
variable {W : Hall} {J Z : Type} [Fintype J] [DecidableEq J]
    {S : Scale ℕ} {k : LogScale S.U} {C α lo hi : ℝ} {N : ℕ}
    {O : Type*} {b : ℕ → MarkedOrbitBranch W Z} (L : J → LineSource W)
    {s : LineSource W}

lemma inertiaZ_C (T : s.C.TangentialMarking) :
    (inertiaZ T).val.map (Int.castRingHom ℂ) = T.monC s.V :=
  turn_change s.h.bettiIntegral _ _ (T.loc_step (s.C.exists_good T.cusp W.zero).choose_spec)

lemma short_ray {u : Ultrafilter ℕ} {k : LogScale u} (hc : 0 < C) (θ : ℕ → ℝ) :
    Short k (ray k C θ) := by
  let b := C / (2*Real.pi)
  refine ⟨b + 1,?_⟩
  filter_upwards [k.grows.eventually (eventually_ge_atTop 1)] with i h
  let v := sectorW (C * k.height i) (θ i)
  have eq : v.im = b*k.height i := by
    change C * k.height i / (2*Real.pi) = _
    unfold b
    ring
  have hb : 0 < b := by unfold b; positivity
  have hi : 0 ≤ k.height i := by linarith
  have he := norm_sub_le (strip v - Complex.I * v.im) (-(Complex.I * v.im))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,eq,Real.norm_of_nonneg (mul_nonneg hb.le hi)] at he
  apply he.trans
  have hdist := strip_dist v
  rw [eq] at hdist
  linarith

lemma inertia_lower {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    (h : T.Tuning 0 s.V U) {wt : s.I → ℤ} (a : AdaptedWeight (U.fiber W.zero) wt) :
    Lowering (inertiaZ T) wt := by
  apply lowering_limit (F := T.flag s.V W.zero) a
  rw [inertiaZ_C]
  exact h.limit W.zero

variable [FullBand.Core] (G : O → ∀ z, ChartGrid (packetHours (blocks L) (family L) b) k N z)

abbrev picks (p : Rotations (fun m z => (G m z).device (charts L) hi) lo C) := p.1.dev.pick
abbrev turns (p : Rotations (fun m z => (G m z).device (charts L) hi) lo C) :=
  fun i => spin (sectorW (C * k.height i) (p.2.θ i))
abbrev rays (p : Rotations (fun m z => (G m z).device (charts L) hi) lo C) :=
  ray k C p.2.θ

variable (j : J) {T : (L j).C.TangentialMarking} {U : HodgeSystem 2 W (L j).I}
  (h : T.Tuning 0 (L j).V U) (x : U.Integral) (wt : (L j).I → ℤ)
set_option maxHeartbeats 740000 in
theorem orbit_eq :
    orbitTurn (lo := lo) (hi := hi) (C := C) L G j h wt =
      OrbitScores (i := fun p : Rotations (fun m z => (G m z).device (charts L) hi) lo C => p.1.z) (br := b)
        (picks L G) (turns L G) (rays L G) S U x wt (inertiaZ T) := by
  funext p
  have l : logarithm (T.monC (L j).V) = generator (inertiaZ T) :=
    congrArg _ (inertiaZ_C T).symm
  have f : (fun i => viaZ h.reach (b i) (p.1.dev.pick i)) =
      (fun i => x.onAnchorZ ((b i).jump (p.1.dev.pick i))) := funext fun i => viaZ_eq _ _ _ x
  unfold orbitTurn orbitFlag atTurn shoreScore
  simp only [l,fun i => congrFun f i]
  rfl

end AbsoluteHodge.Bridge.Disk.LineSource
