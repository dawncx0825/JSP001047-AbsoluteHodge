module

public import Geometry.Orbit
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Statement
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.PanEt

/-! Over algebraic fields the very-general comparison, when available,
works at the prescribed embedding. No change of the Hodge vector is made. -/

public section
namespace AbsoluteHodge
open Matrix OAI.NumberTheory.Transcendence Groups MumfordTate.Spec

variable {K : Type} [Field K] [CharZero K] {s : K →+* ℂ}
    {n : Type} [Fintype n] [DecidableEq n]

theorem all_of_very_general [Algebra.IsAlgebraic ℚ K] (h : ManyEmbeddings K)
    {P : (K →+* ℂ) → Prop} (hp : VeryGeneral P) (s : K →+* ℂ) : P s := by
  obtain ⟨r,x,hx⟩ := h.tbasis
  obtain ⟨E,hc,h0,hs⟩ := hp r x hx
  obtain ⟨t,ht⟩ := h.exists_embedding r x hx E hc h0
  have e : s ∘ x = t ∘ x := funext fun i =>
    False.elim (hx.1.transcendental i (Algebra.IsAlgebraic.isAlgebraic (x i)))
  exact hs s (by rw [e]; exact ht)

theorem algebraic_compared [Algebra.IsAlgebraic ℚ K] (h : Assertions K)
    (X : Lens s n) (hg : Generated s X) : Compared X :=
  all_of_very_general h.manyEmbeddings h.compared s X hg

omit [CharZero K] in
theorem compared_orbit {X : Lens s n} (hc : Compared X) {v : n → ℂ}
    (h : (X.restrict ⊤ LI.hod).IsInvariant v) (p : Nat.Primes) :
    (Set.range fun σ => (X.T (.et p σ)).val *ᵥ v).Finite := by
  have hf := View.finite_move (n := n) .x v (G := Mono X p) (fun g hg =>
    h.fixed_group (g := g) (by change g ∈ X.mt LI.hod; rw [hc p]; exact hg))
  apply hf.subset
  rintro _ ⟨g,rfl⟩
  exact ⟨X.T (.et p g),subset_zSubgroupClosure _ ⟨g,rfl⟩,rfl⟩

end AbsoluteHodge
