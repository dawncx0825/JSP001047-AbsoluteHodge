module
public import Bridge.ScreenPPRegenerate
public import Bridge.ScreenPPOrbitHorizontal
public import Bridge.ScreenPPOrbitTotal
public import Bridge.BasisForward
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths

/-! Every seeded system admits a weight-adapted ambient line. The limit lattice is integral at every choice of base mark. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.LineSource
open Matrix Filter OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OrbitFrame ArithmeticOrbits
attribute [local instance] binary
variable {W : Hall} {s : LineSource W}
    {T : s.C.TangentialMarking} {U : HodgeSystem 2 W s.I}
    {n : Type} [Fintype n] [DecidableEq n] {Y : HodgeSystem 2 W n}

theorem tuning_integral (h : T.Tuning 0 s.V U) : U.Integral := by
  have : Nonempty W.Mark := ⟨W.zero⟩
  obtain ⟨a,ha⟩ := W.dense_loc_injective.nonempty
  intro x y r
  let p := ((W.rope a).symm.trans (W.moor x y r)).trans (W.rope a)
  obtain ⟨σ,c,hσ⟩ := W.via_full (x := W.loc a) (y := W.loc a) ha ha p
  obtain ⟨g,hg⟩ := via_integral h.reach σ.toRingHom c
  refine ⟨g,?_⟩
  rw [hσ] at hg
  unfold p at hg
  rw [ArithmeticSystem.tr_trans _ _ W.zero,ArithmeticSystem.tr_trans _ _ W.zero,
    ArithmeticSystem.tr_symm,ArithmeticSystem.tr_rope,inv_one,mul_one,one_mul] at hg
  exact hg.trans (ArithmeticSystem.onAnchor_moor _ _ _ _)

theorem adapted_source (h : Y.Seeded) :
    ∃ (s : LineSource W) (T : s.C.TangentialMarking) (U : HodgeSystem 2 W s.I) (w : s.I → ℤ),
      T.Tuning 0 s.V U ∧ AdaptedWeight (U.fiber W.zero) w ∧ Y.Hidden U (T.mon s.V.toArithmeticSystem) := by
  obtain ⟨C,T,a,k,V,U,i,q,h⟩ := h
  obtain ⟨D,w,hw⟩ := choose_frame U
  let B := GeneralLinearGroup.map (Int.castRingHom ℚ) D
  have b := reframe_block D h.block
  have hid : Y.Hidden U (T.mon V.toArithmeticSystem) := ⟨k,i,q,h.unwinds⟩
  exact ⟨ofBlock b,T,reframe U B,w,b.tuning,hw,re_hidden B hid⟩

end AbsoluteHodge.Bridge.Disk.LineSource
