module
public import Bridge.HodgeArcOrbit
public import Bridge.HodgeSeeds

/-! Reduce the extra profile clause to local passage through the
given subquotient. There are no arithmetic tests in this local question. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Filter Disk Disk.LineSource OrbitFrame
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open PeriodBounds.HodgeBounds FourierGates PeriodBounds.SchwarzBounds PP K1
open Schanuel.MovingFlags DigitWindows LimitStates FlagInterpolation SurfaceEnergy Device Topology
open ArithmeticOrbits
attribute [local instance] binary FieldComparison.CentroidCosts.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds FullBand.Core.holds ResidueTerms.Claims.holds stock OriginalSpaceLaws.holds
variable {W : Hall} {I : Type} [Fintype I] [DecidableEq I]
    {s : LineSource W} {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    {w : s.I → ℤ} {Y : HodgeSystem 2 W (Option I)}
local notation "labels" => Option (Fin 1)

def PassProfile (s : LineSource W) (T : s.C.TangentialMarking) (U : HodgeSystem 2 W s.I)
    (w : s.I → ℤ) (Y : HodgeSystem 2 W (Option I)) (y : Y.Integral) (N : ℕ) : Prop :=
  ∀ {S : Scale ℕ} {k : LogScale S.U}, S.Trace k →
    ∀ {b : ℕ → MarkedOrbitBranch W labels}, MarkedOrbitBranch.Clusters S.U b →
    ∀ (p : ∀ j, Pick (b j).leaf (some 0)) (t : Tint S k N) (C : ℝ),
    0 < C → t.c < C →
    Standard (t.L.state (.one w (orbitFlag (S := S) T U k C
      (fun i => (b i).plays (p i)) (fun _ => 0)))) →
    Standard (t.L.state ((weightScreen Y y 0).score S b p).diag)

set_option maxHeartbeats 1600000 in
theorem diagonal_of_transfer (h : T.Tuning 0 s.V U)
    (aw : AdaptedWeight (U.fiber W.zero) w) (y : Y.Integral) {N : ℕ}
    (pass : PassProfile s T U w Y y N) :
    DiagonalGrid (fun _ : Unit => s) (weightScreen Y y 0) N := by
  intro α lo hi win τ _ v hv V r S k b sch env
  let L := fun _ : Unit => s
  let d := packetHours (blocks L) (family L) b
  obtain ⟨G,C,gr,hC,bd⟩ := uniform_grids (d := d)
    (.inl rfl) sch.scale.tr env.big env.size (Ultrafilter.of_le (atTop : Filter ℕ)) (charts L) hi lo
  have cl : MarkedOrbitBranch.Clusters S.U b := by
    rw [sch.ultra]
    exact fun u hu => Filter.Eventually.filter_mono (Ultrafilter.of_le _) (sch.cluster u hu)
  refine ⟨G,gr,⟨C,bd⟩,?_⟩
  intro m
  refine ⟨∅,Set.countable_empty,?_⟩
  intro β hb _ inside safe
  let a := (G m (some 0)).device (charts L) hi
  let p : World (ChartGrid.devices (charts L) G hi) lo :=
    ⟨some 0,a,⟨m,rfl⟩,β,inside,hb,safe,fun _ => β,fun _ => ⟨hb.1.le,hb.2.le⟩,tendsto_const_nhds⟩
  exact pass sch.scale.tr cl a.pick p.tint C hC (bd p)
    (orbit_standard L () (T := T) (U := U) (w := w) (hi := hi) h aw sch.scale.tr hC env cl
      gr m (some 0) inside safe (bd p) (fun _ => 0))

theorem row_grid_of_transfer (h : T.Tuning 0 s.V U)
    (aw : AdaptedWeight (U.fiber W.zero) w) (y : Y.Integral)
    (hidden : Y.Hidden U (T.mon s.V.toArithmeticSystem))
    (offer : ∀ᶠ N in atTop, Offers (fun _ : Unit => s) N (Ultrafilter.of atTop))
    (pass : ∃ᶠ N in atTop, PassProfile s T U w Y y N) :
    LineData Y s ∧ ∃ᶠ N in atTop, DiagonalGrid (fun _ : Unit => s) (weightScreen Y y 0) N :=
  ⟨⟨⟨T,U,w,h,aw,hidden⟩,offer⟩,pass.mono fun _ e => diagonal_of_transfer h aw y e⟩

#print axioms row_grid_of_transfer
end AbsoluteHodge.Bridge.RankTest
