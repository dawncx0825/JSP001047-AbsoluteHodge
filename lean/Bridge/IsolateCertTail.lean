module
public import Bridge.IsolateDyadic

/-! A certificate descends the orbit span only eventually. Preserve the
actual subsequence quantifiers in the simultaneous packet selection. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Filter Topology OAI.NumberTheory.Transcendence.MumfordTate.Spec
variable {n : Type} [Fintype n] [DecidableEq n] {v : n → ℤ}
  {B : Pairing (Option n)} {G : Filtration (Option n)}

theorem dyadic_tail_fixed (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (D : ℕ → Space n) (hv : ∀ᶠ k in atTop, markedRow v ∈ D k)
    (hd : ∀ᶠ k in atTop, rationallyGenerated (D k))
    (select : BadRanks B G v (integralSlice ∘ D)) :
    ∀ᶠ k in atTop, ∀ w ∈ D k, w.1 = 1 → w = markedRow v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.and hd)
  let D' := fun k => D (N+k)
  have hs : BadRanks B G v (integralSlice ∘ D') := by
    intro ψ q hψ hq hh
    exact select (fun k => N + ψ k) q
      (fun _ _ h => Nat.add_lt_add_left (hψ h) N) hq hh
  have ht := eventually_dyadic_fixed hg h1 D'
    (fun k => (hN (N+k) (Nat.le_add_right _ _)).1)
    (fun k => (hN (N+k) (Nat.le_add_right _ _)).2) hs
  obtain ⟨M,hM⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_ge_atTop (N+M)] with k hk
  have h := hM (k-N) (by omega)
  unfold D' at h
  rwa [Nat.add_sub_of_le (by omega : N ≤ k)] at h

end AbsoluteHodge.Isolate
