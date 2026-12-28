module
public import Bridge.OrbitRealDualBell
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BlockData

/-! Torsor frames of the original integral arithmetic system, pulled to
the marked punctured line. Betti and arithmetic changes agree at every
level, including level zero. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk
open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.HodgeBounds
variable [Digit] {W : Hall} {I : Type} [Fintype I] [DecidableEq I]

section
variable {V : ArithmeticSystem Digit.val W I} {int : V.Integral}
    (fr : ArithmeticSystem.TorsorFrame int) (h : V.BettiIntegral)

theorem dock_change (int : V.Integral) (s t : W.Mark) (e : W.loc s = W.loc t) :
    int.trZ s t (W.dock e) = GeneralLinearGroup.map (Int.castRingHom ℤ_[Digit.val])
      (changeZ h s t e) := by
  apply ArithmeticSystem.Integral.up_injective
  rw [int.up_trZ,V.tr_dock,← changeZ_up h]
  ext i j
  simp [GeneralLinearGroup.map_apply]

theorem turn_frame (n : ℕ) (s t : W.Mark) (e : W.loc s = W.loc t) :
    (fr.T n).push (GeneralLinearGroup.map (Int.castRingHom (DigitRing n)) (changeZ h s t e))
      (fr.frame n s).toRingHom = (fr.frame n t).toRingHom := by
  have ht := congrArg (fun u => u.toRingHom) (fr.tr_frame n s t (W.dock e))
  have eq : ArithmeticSystem.toDigitRing n (int.trZ s t (W.dock e)) =
      GeneralLinearGroup.map (Int.castRingHom (DigitRing n)) (changeZ h s t e) := by
    rw [dock_change h]
    ext i j
    simp [ArithmeticSystem.toDigitRing,GeneralLinearGroup.map_apply]
  rw [eq,Torsor.pushSol_toRingHom,Hall.dock,Hall.sol_via,RingHom.id_comp] at ht
  exact ht
end

variable {C : Cage W} {V : HodgeSystem Digit.val C.W I}
    (h : V.IntegralVariation 0) (g : C.Generates V) (hc : C.cusp) (hl : C.large)
    (fr : ArithmeticSystem.TorsorFrame h.integral)

def realBlock : UnmarkedBlock W.A W.Mark where
  I := I
  C := C
  tower := fr.toTower
  P := markedLines C
  brass := markedOfVariation h g
  hole i t := W.loc t i.val
  hyper := hl
  cont i := (Sol.continuous_apply i.val).comp W.loc.continuous
  disjoint t i j he := by
    apply Subtype.ext
    by_contra ne
    have he' := ((C.sep _ i.property _ j.property ne).map (W.loc t).toRingHom).ne_zero
    rw [map_sub] at he'
    exact he' (sub_eq_zero.mpr he)
  centered i t := by
    constructor
    · intro e
      by_contra ne
      have he := ((C.sep _ i.property _ hc ne).map (W.loc t).toRingHom).ne_zero
      rw [sub_zero] at he
      exact he e
    · intro he
      rw [he,map_zero]
  puncturedLine _ _ := ⟨fun h d => h d.val d.property,fun h i hi => h ⟨i,hi⟩⟩

local notation "D" => realBlock h g hc hl fr

def realFrames : (D).Frames :=
  fun n y => (fr.frame n (above C y)).toRingHom

theorem realShown (U : Set W.Mark) : (D).ShownOn U W.eval (realFrames h g hc hl fr) where
  hole _ _ _ := rfl
  aux _ _ := rfl
  lies n y _ := by
    refine ⟨fun r => ?_,?_⟩
    · change fr.frame n (above C y) (algebraMap C.W.A _ (C.baseHom.ψ r)) = _
      rw [Sol.commutes]
      exact DFunLike.congr_fun (above_base C y) r
    · change fr.frame n (above C y) (algebraMap C.W.A _ C.w) = _
      rw [Sol.commutes]
      exact above_w C y
  cont n r := ((fr.continuous_frame n r).comp (above_cont C)).continuousOn
  change n y z e _ := turn_frame fr h.bettiIntegral n _ _ (overlap C e)
  lower le y _ := congrArg (fun s => s.toRingHom) (fr.compat le (above C y))

end AbsoluteHodge.Bridge.Disk
