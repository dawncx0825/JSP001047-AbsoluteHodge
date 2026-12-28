module
public import Bridge.OrbitRealSharp
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPL

/-! Pass the sharp relative pencil to an absolute cohomology summand
disjoint from ambient classes, via the boundary homomorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems Betti Curves

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : HodgeSystem p C.W ι}
    {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (P : VanPacket X B) {a : P.good} {n : ℤ}

theorem irred_delta (h : V.IntegralVariation 0)
    (sharp : SharpVariation (P.tr ℚ (n+1) (a := a) (b := a)))
    (f : (ι → ℚ) →ₗ[ℚ] cohom ℚ (P.Y a) n)
    (outside : ∀ v w, f v = pullH ℚ (subVal (P.Y a)) n w → v = 0)
    (realize : ∀ r : Path a a, ∃ g, C.Orbit V.toArithmeticSystem C.W.zero g ∧
      ∀ v, f (g.val *ᵥ v) = pullH ℚ (P.route r) n (f v)) :
    IrredAtHome C V.toArithmeticSystem := by
  let i : (ι → ℚ) →ₗ[ℚ] P.E ℚ (n+1) a :=
    (δH ℚ (subVal (P.Y a)) (show n+1=n+1 from rfl)).comp f
  refine irred_of_sharp sharp i ?_ ?_ h
  · intro v w he
    apply sub_eq_zero.mp
    have hz : i (v-w) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨b,hb⟩ := (exact_pullH_δH ℚ (subVal (P.Y a)) (show n+1=n+1 from rfl)
      (f (v-w))).mp hz
    exact outside _ b hb.symm
  · intro g
    unfold πpath at g
    induction g with
    | mk r =>
      obtain ⟨t,ht,eq⟩ := realize r
      refine ⟨t,ht,fun v => ?_⟩
      simp only [i,LinearMap.comp_apply,eq,P.tr_δ]

end AbsoluteHodge.Bridge.Disk
