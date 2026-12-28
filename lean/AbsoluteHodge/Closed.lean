module

public import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-! A finite orbit bound persists under Zariski closure. -/

public section

namespace AbsoluteHodge

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups Matrix

/-- The inverse image of a finite set under the orbit map is Zariski closed.
For a subgroup, ordinary Zariski closure agrees with subgroup closure. -/
theorem mem_finite_orbit_closure {n : Type} [Fintype n] [DecidableEq n]
    {S : Set (GL n ℂ)} {v : n → ℂ} {s : Finset (n → ℂ)}
    (hs : ∀ g ∈ S, g.val *ᵥ v ∈ s)
    (hS : ∃ H : Subgroup (GL n ℂ), S = ↑H)
    {g : GL n ℂ} (hg : g ∈ zSubgroupClosure S) : g.val *ᵥ v ∈ s := by
  obtain ⟨H, rfl⟩ := hS
  have hreg : Regular (fun a : GL n ℂ => a.val *ᵥ v) :=
    regular_units_val.matrix_mulVec regular_const
  exact zClosure_minimal (fun a ha => hs a ha)
    ((zClosed_of_finite s.finite_toSet).preimage hreg) (mem_zSubgroupClosure.mp hg)

end AbsoluteHodge
