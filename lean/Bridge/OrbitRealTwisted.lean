module
public import Bridge.OrbitRealTate
public import Bridge.OrbitRealProjective

/-! An actual middle cohomology rail on any even-dimensional
smooth projective slice, with its weight-zero Tate twist. -/
@[expose] public noncomputable section
set_option maxHeartbeats 620000
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Groups MumfordTate.Spec Betti Cell
open PeriodBounds PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems

variable {H : Hall} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {V : HodgeSystem p H I}

theorem twisted_variation {d : ℤ}
    (h : V.Horizontal) (g : ∃ B, V.Glow (2*d) B)
    (u : V.Integral) (b : V.BettiIntegral) :
    (V.tensor (HodgeSystem.tate p H d)).IntegralVariation 0 := by
  have t := h.tensor (HodgeSystem.Horizontal.powers p H Unit d)
  obtain ⟨A,ha⟩ := g
  obtain ⟨B,hb⟩ := tate_glow (H := H) (p := p) d
  have glow := ha.tensor hb
  rw [show 2*d + -2*d = 0 by ring] at glow
  obtain ⟨L,lo,hi⟩ := span_of_horizontal t
  obtain ⟨P,_,_,hp⟩ := glow.exists_polar L lo hi
  have int : (HodgeSystem.tate p H d).Integral := ArithmeticSystem.powers_integral
  have bet : (HodgeSystem.tate p H d).BettiIntegral := by
    intro x y e
    exact ⟨1,map_one _⟩
  exact ⟨tensor_lattice u int,tensor_betti b bet,t,P,hp⟩

variable [ProjectivePolarizations] [GriffithsVariation]
  [BettiMarkingLaws] [MarkedGeneratorLaws] {Y : SchFT H.A}

theorem marked_twist (p : ℕ) [Fact p.Prime] (hs : Smooth Y.π)
    (hp : IsProjective Y.π) {r d : ℤ} (hr : r = 2*d) :
    ∃ (n : ℕ) (m : Marking H (Fin n) (single Y) r) (R : HodgeSystem p H (Fin n)),
      m.Lattice ∧ m.DefinesRail R ∧
        (R.tensor (HodgeSystem.tate p H d)).IntegralVariation 0 := by
  have c := Projection.admissible (H := H) (Z := Y)
  obtain ⟨n,m,hm⟩ := BettiMarkingLaws.lattice H (BettiMarkingLaws.solid c) r
  obtain ⟨R,e,_⟩ := MarkedGeneratorLaws.rail p c m
  obtain ⟨hu,hb⟩ := BettiMarkingLaws.integral e.toDefinesArithmeticTransport hm
  have hg := ProjectivePolarizations.polar_single hs hp m e
  refine ⟨n,m,R,hm,e,twisted_variation (GriffithsVariation.horizontal c e) ?_ hu hb⟩
  rw [← hr]
  exact hg

end AbsoluteHodge.Bridge.Disk
