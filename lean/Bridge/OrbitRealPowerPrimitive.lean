module
public import Bridge.OrbitRealPowerDisk

/-! Choose the ramification at one base, then descend unipotence to every geometric primitive quotient. -/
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

include Y T in
theorem power_primitive (adm : Centered.Admits (Arc.wind c 1) (Cuts.stage P.C) P.χ) :
    ∃ r : ℕ, r ≠ 0 ∧ ∀ {J : Hall} {Q : O.D.Platform J} (Z : Output O Q)
      (U : Q.C.TangentialMarking), Centered.Admits (Arc.wind c r) (Cuts.stage Q.C) Q.χ →
        IsNilpotent (U.monC Z.det.V - 1) := by
  obtain ⟨r,hr,h⟩ := power_choice T Y.twisted
  have g : IsNilpotent (((T.mon Y.R.toArithmeticSystem)^r).val - 1) := by
    refine nil_intertwine (unitCopy _).symm (fun v => ?_) h
    apply (unitCopy _).injective
    rw [LinearEquiv.apply_symm_apply,unit_mon T Y.R d r,LinearEquiv.apply_symm_apply]
  refine ⟨r,hr,fun {J Q} Z U branch => ?_⟩
  obtain ⟨L,e⟩ := power_match Y T Z U adm branch hr
  have k := nil_intertwine L e g
  have s := nil_intertwine (unitCopy _) (unit_mon U Z.R d 1) (by rw [pow_one];exact k)
  apply Cage.TangentialMarking.nil_epi Z.det.u Z.det.epi
  have t := (nil_rat _ _).mp s
  rw [pow_one] at t
  exact t

end AbsoluteHodge.Bridge.Disk.Layers.Front
