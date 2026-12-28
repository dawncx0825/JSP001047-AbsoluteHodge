module
public import Bridge.OrbitRealPowerPaths

/-! A single power chosen at one base controls vertical inertia of every ramified model over every base. -/
@[expose] public noncomputable section
set_option maxHeartbeats 780000
namespace AbsoluteHodge.Bridge.Disk.Layers.Front
open AlgebraicGeometry CategoryTheory Limits Metric Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M Betti Cell Curves Cultivation Ambient
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies Projection Puiseux

variable [Digit] [Analytic.Connectivity] [AnalyticMoves]
    {d : ℕ} {F : Front d}
    {O : Tests (F := F.pad) (X := F.X) F.product a₁ a₂ d}
    {H : Hall} {P : O.D.Platform H} (Y : Output O P)
    (T : P.C.TangentialMarking)
    {J : Hall} {Q : O.D.Platform J} (Z : Output O Q)
    (U : Q.C.TangentialMarking)
    {c : Bubble O.σ} {r : ℕ}

theorem power_match (adm : Centered.Admits (Arc.wind c 1) (Cuts.stage P.C) P.χ)
    (branch : Centered.Admits (Arc.wind c r) (Cuts.stage Q.C) Q.χ) (hr : r ≠ 0) :
    ∃ L : (Fin Y.rank → ℚ) ≃ₗ[ℚ] (Fin Z.rank → ℚ),
      ∀ v, L (((T.mon Y.R.toArithmeticSystem)^r).val *ᵥ v) =
        (U.mon Z.R.toArithmeticSystem).val *ᵥ L v := by
  obtain ⟨δ,dpos,small⟩ := radius_power (f := fun x => ‖x‖ < P.C.r (H.loc H.zero))
    (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using P.C.r_pos T.cusp (H.loc H.zero)))) hr
  let ε := min δ (Q.C.r (J.loc J.zero))
  have hε : 0 < ε := lt_min dpos (Q.C.r_pos U.cusp _)
  have left (z : sector ε) : P.C.Good H.zero (z.val*r) := by
    rw [Cage.Good,q_mul_nat]
    exact small (q z.val) (lt_of_lt_of_le z.property (min_le_left ..))
  have right (z : sector ε) : Q.C.Good J.zero (z.val*(1:ℕ)) := by
    rw [Nat.cast_one,mul_one]
    exact lt_of_lt_of_le z.property (min_le_right ..)
  have := sector_simplyConnected hε
  let w : sector ε := Classical.choice inferInstance
  let γ := PathConnectedSpace.somePath w (skyStep w)
  obtain ⟨e,em⟩ := spiral_end T w r left Y.R.toArithmeticSystem
  obtain ⟨f,fm⟩ := spiral_end U w 1 right Z.R.toArithmeticSystem
  rw [pow_one] at fm
  rw [← em,← fm]
  refine equate_loops Y Z (γ.map (spiral T _ r left).continuous)
    (γ.map (spiral U _ 1 right).continuous) e f (fun i => ?_)
  have k := right (γ i)
  simp only [Nat.cast_one] at k
  change overMark P.M (T.atZ H.zero ((γ i).val*r)) = overMark Q.M (U.atZ J.zero ((γ i).val*(1:ℕ)))
  rw [Nat.cast_one]
  exact equally_wound Y T Z U adm branch (left (γ i)) k

end AbsoluteHodge.Bridge.Disk.Layers.Front
