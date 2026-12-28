module
public import Bridge.OrbitRealEndpoint
public import Bridge.OrbitRealPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! Actual algebraic pullback along the auxiliary section, followed
by restriction to a cycle inside the member at that section. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
    {X : Cell (SchFT C.W.A)} {Y Z : Cell (SchFT W.A)}
    {n : ℤ} (m : Marking C.W J X n) (k : Marking W L Z n)
    (u : Cell.Along Y X (Sp.map C.gate.ψ))
    (i : Z ⟶ Y)

def atGate (s : W.Mark) (v : J → ℚ) : Y.HB (W.seat (W.loc s)) ℚ n :=
  u.pullB ℚ n (C.gate.seatOfEq (C.gate.loc_lift s).symm)
    ((m.b (C.gate.lift s)).equivFun.symm v)

variable [BettiMarkingLaws] [MarkedGeneratorLaws]
    {R : HodgeSystem p C.W J} {T : HodgeSystem p W L}
    (hx : Compatible X) (hy : Compatible Y) (hz : Compatible Z)
    (hm : m.DefinesRail R) (hk : k.DefinesRail T) (hu : u.IsCart)

include hx hy hz hm hk hu in
theorem gate_restriction :
    ∃ f : (R.pull C.gate).Map T, ∀ s v,
      Cell.pullB (W.seat (W.loc s)) ℚ n i (atGate m u s v) =
        (k.b s).equivFun.symm (f.β *ᵥ v) := by
  obtain ⟨m',h⟩ := BettiMarkingLaws.pull m C.gate u hu
  have hr := MarkedGeneratorLaws.rail_pull hx hu h hm
  obtain ⟨f,hf⟩ := MarkedGeneratorLaws.rail_map hy hz hr hk i
  refine ⟨f,fun s v => ?_⟩
  simp only [atGate,Module.Basis.equivFun_symm_apply,map_sum,map_smul,h s]
  exact (hf s).mulVec v

end AbsoluteHodge.Bridge.Disk
