module
public import Bridge.IsolateRows

/-! The packet argument for an arbitrary sequence of marked integral
row sets. The ranks may vary and the sets need not be finite. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Filter Topology OAI.NumberTheory.Transcendence.MumfordTate.Spec
variable {n : Type} [Fintype n] [DecidableEq n] {q : ℕ} {v : n → ℤ}
  {B : Pairing (Option n)} {G : Filtration (Option n)}

/-- Only the arithmetic selection and local residue estimate are requested
after passing to a subsequence with a real limiting quotient. -/
def Selection (B : Pairing (Option n)) (G : Filtration (Option n)) (v : n → ℤ)
    (S : ℕ → Set (n → ℤ)) (q : ℕ) : Prop :=
  ∀ (φ : ℕ → ℕ) (π : Proj (Option n) q) (P : ℕ → Proj (Option n) q), StrictMono φ →
    Tendsto P atTop (𝓝 π) → Function.Surjective π → (∀ x, π (star x) = star (π x)) →
    (∀ k, Function.Surjective (P k) ∧
      LinearMap.ker (P k).toLinearMap = rowKernel (S (φ k))) →
    ∃ m, ∃ T : PacketComparison (rowFunctional v) G q m,
      ResidueRule B.L G (rowFunctional v) π P T.R T.η T.err T.quotient

/-- Convert the single arithmetic selection to Tests at the actual dyadic
rank. All geometric hypotheses involving kernels are now consequences. -/
theorem tests_from_rows (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (S : ℕ → Set (n → ℤ)) (hv : ∀ k, v ∈ S k)
    (hd : ∀ k, finrank ℚ_[2] (rowSpace (S k)) = q) (select : Selection B G v S q) :
    ∃ m, Nonempty (Tests q m) :=
  tests_from_kernels hg (rowFunctional_ne v) h1 (fun k => rowKernel (S k))
    (fun k => (quotient_dim (S k)).trans (hd k)) (fun k => rowKernel_star (S k))
    (fun k => rowKernel_le (hv k)) select

/-- Only ranks greater than one require arithmetic estimates. -/
def BadRanks (B : Pairing (Option n)) (G : Filtration (Option n)) (v : n → ℤ)
    (S : ℕ → Set (n → ℤ)) : Prop :=
  ∀ (ψ : ℕ → ℕ) (q : ℕ), StrictMono ψ → 1 < q →
    (∀ k, finrank ℚ_[2] (rowSpace (S (ψ k))) = q) → Selection B G v (S ∘ ψ) q

private theorem constant_subsequence {d : ℕ → ℕ} {b : ℕ}
    (hb : ∀ k, d k ≤ b) (h : ∃ᶠ k in atTop, 1 < d k) :
    ∃ (ψ : ℕ → ℕ) (q : ℕ), StrictMono ψ ∧ 1 < q ∧ ∀ k, d (ψ k) = q := by
  have hh : ∃ᶠ k in atTop, ∃ q ∈ Finset.range (b+1), 1 < q ∧ d k = q :=
    h.mono fun k hk => ⟨d k,Finset.mem_range.mpr (Nat.lt_succ_of_le (hb k)),hk,rfl⟩
  obtain ⟨q,_,hq⟩ := (frequently_exists_finset _).mp hh
  choose f hf he using frequently_atTop'.mp hq
  let ψ := fun k : ℕ => f ((f^[k]) 0)
  refine ⟨ψ,q,strictMono_nat_of_lt_succ (fun k => ?_),(he 0).1,fun _ => (he _).2⟩
  simp only [ψ,Function.iterate_succ_apply']
  exact hf _

theorem eventually_equal (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (S : ℕ → Set (n → ℤ)) (hv : ∀ k, v ∈ S k) (select : BadRanks B G v S) :
    ∀ᶠ k in atTop, ∀ w ∈ S k, w = v := by
  let d := fun k => finrank ℚ_[2] (rowSpace (S k))
  have hd : ∀ᶠ k in atTop, d k ≤ 1 := by
    by_contra h
    have hf : ∃ᶠ k in atTop, 1 < d k := (not_eventually.mp h).mono fun _ => lt_of_not_ge
    obtain ⟨ψ,q,hψ,hq,he⟩ := constant_subsequence (fun k => (rowSpace (S k)).finrank_le) hf
    obtain ⟨m,⟨T⟩⟩ := tests_from_rows hg h1 (S ∘ ψ) (fun k => hv (ψ k)) he
      (select ψ q hψ hq he)
    exact (not_lt_of_ge T.rank_le_one) hq
  exact hd.mono fun k hk _ hw => marked_rows_equal hw (hv k) hk

/-- The source of the rows may be an ambient orbit containing the actual
integral monodromy orbit. The groups and their images may vary with k. -/
theorem eventually_fixed (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    {H : ℕ → Type} [∀ k, Group (H k)] (ρ : ∀ k, H k →* GL n ℤ)
    (S : ℕ → Set (n → ℤ)) (hS : ∀ k, intOrbit (ρ k) v ⊆ S k)
    (select : BadRanks B G v S) :
    ∀ᶠ k in atTop, ∀ h : H k, (ρ k h).val *ᵥ v = v := by
  have hv (k : ℕ) : v ∈ S k := hS k ⟨1,by simp⟩
  exact (eventually_equal hg h1 S hv select).mono fun k hk h =>
    hk _ (hS k ⟨h,rfl⟩)

end AbsoluteHodge.Isolate
