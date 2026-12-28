module
public import Bridge.PolarGuard
public import Bridge.OrbitRealCycle
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec
open IteratedPeriods PeriodBounds.MarkedSystems
open PeriodBounds DigitWindows

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Unique J] {p : ℕ} [Fact p.Prime] {C : Cage W} {V : HodgeSystem p C.W I} {U : HodgeSystem p W J}

/-- Generation produces a nonzero quotient at the section. This forces the
weight and the Hodge flag needed on the character, with no trace comparison. -/
theorem generated_variation [Nonempty I] (h : V.IntegralVariation 0)
    (u : U.Integral) (b : U.BettiIntegral)
    (g : C.Generates (V.dual.tensor (U.pull (down C)))) :
    (V.dual.tensor (U.pull (down C))).IntegralVariation 0 := by
  obtain ⟨v,hv,hn⟩ := generates_nonzero g
  rw [HodgeSystem.pull_tensor,HodgeSystem.pull_dual,← HodgeSystem.pull_comp,down_gate,
    HodgeSystem.pull_id] at hv
  obtain ⟨f,hf⟩ := map_of_guards hv hn
  have hp := h.pull C.gate
  exact extend_variation (inverse_variation h) (b.pull _) (u.pull _)
    ((hp.horizontal.epi (nonzero_epi f hf)).pull _) (fun x => line_zero hp f hf ((down C).lift x))

variable {T : HodgeSystem p W Unit} {q : ℤ}

theorem top_variation [Nonempty I] (h : V.IntegralVariation 0)
    (u : T.Integral) (b : T.BettiIntegral)
    (g : C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate p W q)).pull (down C)))) :
    (V.dual.tensor ((T.tensor (HodgeSystem.tate p W q)).pull (down C))).IntegralVariation 0 := by
  let : Unique (Unit × Unit) := ⟨⟨((),())⟩,fun _ => Subsingleton.elim ..⟩
  have int : (HodgeSystem.tate p W q).Integral := ArithmeticSystem.powers_integral
  have bet : (HodgeSystem.tate p W q).BettiIntegral := by
    intro x y e
    exact ⟨1,map_one _⟩
  exact generated_variation h (tensor_lattice u int) (tensor_betti b bet) g

def LineSource.of_top [Digit] [Nonempty I] {V : HodgeSystem Digit.val C.W I}
    {T : HodgeSystem Digit.val W Unit}
    (h : V.IntegralVariation 0) (u : T.Integral) (b : T.BettiIntegral)
    (g : C.Generates (V.dual.tensor ((T.tensor (HodgeSystem.tate Digit.val W q)).pull (down C))))
    (hc : C.cusp) (hl : C.large) : LineSource W :=
  ⟨C,_,_,top_variation h u b g,g,hc,hl⟩

end AbsoluteHodge.Bridge.Disk
