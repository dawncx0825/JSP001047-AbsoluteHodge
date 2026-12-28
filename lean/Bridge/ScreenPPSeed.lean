module
public import Bridge.ScreenPPShore

/-! The genuine arithmetic transport and both actual Hodge filtrations are readable in every boundary turn, given the bounded-sector metric estimate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux HodgeBounds SchwarzBounds
open Matrix Filter PP Schanuel.MovingFlags LimitStates FlagInterpolation Topology Device

variable [Digit] [FullBand.Core] {W : Hall} {J Z : Type} [Fintype J] [DecidableEq J]
    {S : Scale ℕ} {k : LogScale S.U} {C α lo hi : ℝ} {N : ℕ}
    {O : Type*} {b : ℕ → MarkedOrbitBranch W Z} (L : J → LineSource W)

variable (G : O → ∀ z, ChartGrid (packetHours (blocks L) (family L) b) k N z)

abbrev branchMark (p : Rotations (fun m z => (G m z).device (charts L) hi) lo C) := fun i => (b i).plays (p.1.dev.pick i)

lemma converge (cl : MarkedOrbitBranch.Clusters S.U b) (p : Rotations (fun m z => (G m z).device (charts L) hi) lo C) :
    Tendsto (branchMark L G p) S.U (𝓝 W.zero) :=
  fun _ h => (cl _ h).mono fun i hi => hi (p.1.dev.pick i)

variable (j : J) {T : (L j).C.TangentialMarking} {U : HodgeSystem Digit.val W (L j).I}
    (ht : T.Reach (L j).V.toArithmeticSystem U.toArithmeticSystem) (wt : (L j).I → ℤ)

def atTurn (p : Rotations (fun m z => (G m z).device (charts L) hi) lo C) : Score S (L j).I :=
  shoreScore S k C wt ht b p.1.dev.pick p.2.θ

set_option maxHeartbeats 1400000 in
theorem raw_border (tr : S.Trace k) (hc : 0 < C) (hl : 0 < lo)
    (env : KEnv k (packetHours (blocks L) (family L) b) (charts L) N α) (cl : MarkedOrbitBranch.Clusters S.U b)
    (frame : AtShore (L j) T k C wt) :
    Border (atTurn (lo := lo) (hi := hi) (C := C) L G j ht wt) := by
  let y (p : Rotations (fun m z => (G m z).device (charts L) hi) lo C) (i : ℕ) := shoreMark T (branchMark L G p i)
    (sectorW (C * k.height i) (p.2.θ i))
  refine chart_border (G := G) (E := charts L) j (env.plays j)
    (atTurn (lo := lo) (hi := hi) (C := C) L G j ht wt)
    tr hc hl env.spread (fun i => sector L (b i) j T) y ?_ ?_ ?_
  · intro p
    exact frame.frames hc _ (converge L G cl p) p.2.θ
  · intro p
    have eq : fuse S.U ((L j).chart.F ∘ y p) = _ :=
      shore_flag (T := T) (k := k) hc _ (converge L G cl p) p.2.θ
    apply congrArg
    exact (shore_pack (C := C) (k := k) (wt := wt) ht b p.1.dev.pick p.2.θ).trans
      (congrArg (Pack.one wt) eq.symm)
  · intro p
    filter_upwards [shore_good (s := L j) k C hc _ (converge L G cl p) p.2.θ] with i h
    have e : y p i = _ := shoreMark_eq (T := T) h
    rw [e]
    exact strip_send L (b i) j T ht (p.1.dev.pick i) _ _ h

end AbsoluteHodge.Bridge.Disk.LineSource
