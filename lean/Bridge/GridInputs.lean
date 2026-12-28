module
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.GridFields

/-! Extract the two point orbit bound needed by the archimedean profiles
from the grid speed at cardinality two, on both filters. -/
public section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds Filter

theorem grid_inputs : Vec.GridInputs := by
  intro inst facts α B t P K N W speed G
  have ok (i j) (hi : Grid.In N i) (hj : Grid.In N j) : ∀ b, Grid.In N (pick i j b) := by
    rintro (_|_)
    · exact hi
    · exact hj
  have eq (i j) (k : α) : StateSpace.cfamily (fun b => W.raw (pick i j b) k) =
      pair (W.raw i k) (W.raw j k) := by
    unfold pair
    apply congrArg
    funext b
    cases b <;> rfl
  constructor
  · refine ⟨K.grows (eventually_ge_atTop 1),fun i h => (G.good h).maxwell,?_,
      fun _ _ h => G.energy h⟩
    intro i j hi hj
    refine ⟨speed (Nat.card Bool),?_⟩
    filter_upwards [G.rate (pick i j) (ok i j hi hj)] with k hk
    rw [← eq]
    exact hk
  · intro b all h
    refine ⟨Eventually.of_forall h,fun i hi => Eventually.of_forall (fun k =>
      all.maxwell i k hi),?_,fun _ _ hd => G.energy hd⟩
    intro i j hi hj
    refine ⟨speed (Nat.card Bool),Eventually.of_forall fun k => ?_⟩
    rw [← eq]
    exact all.rate (pick i j) k (ok i j hi hj)

end AbsoluteHodge.Bridge.PP

