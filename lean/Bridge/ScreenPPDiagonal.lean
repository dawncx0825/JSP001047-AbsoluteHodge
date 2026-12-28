module
public import Bridge.ScreenPPLadder

/-! Extract a two-sided path by a single diagonal choice. The path costs and all countably many tests at the two distinguished vertices converge to zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP.Ladder

open Filter Topology

variable {Ω X : Type*} {Y : Ω → Type*} {L : Ladder X} {F : Filter Ω}

/-- Fit countably many eventual finite tests by increasing the index at a rate
adapted to the filter. No completeness assumption on the set of paths is needed. -/
lemma fit {n : Ω → ℕ} (hn : Tendsto n F atTop)
    (P : ℕ → Ω → Prop) (h : ∀ k, ∀ᶠ i in F, P k i) :
    ∃ f : Ω → ℕ, Tendsto f F atTop ∧ ∀ᶠ i in F, P (f i) i := by
  classical
  let f (i : Ω) := Nat.findGreatest (fun k => P k i) (n i)
  have hit (k : ℕ) : ∀ᶠ i in F, k ≤ f i ∧ P (f i) i := by
    filter_upwards [hn.eventually (eventually_ge_atTop k), h k] with i hi hk
    exact ⟨Nat.le_findGreatest hi hk, Nat.findGreatest_spec (P := fun k => P k i) hi hk⟩
  exact ⟨f, tendsto_atTop.2 (fun k => (hit k).mono (fun _ hx => hx.1)),
    (hit 0).mono (fun _ hx => hx.2)⟩

private def tol (n : ℕ) : ℝ := (1/2 : ℝ)^n

private lemma tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

private lemma zero_of_bound {n : Ω → ℕ} (hn : Tendsto n F atTop)
    {a : Ω → ℝ} (h : ∀ᶠ i in F, |a i| ≤ tol (n i)) : Tendsto a F (𝓝 0) := by
  have z : Tendsto tol atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (tendsto_zero_iff_abs_tendsto_zero a).mpr (squeeze_zero' (.of_forall fun _ => abs_nonneg _) h (z.comp hn))

def Probe (Y : Ω → Type*) := ℕ → (i : Ω) → Y i → ℝ

def Tests (F : Filter Ω) (q : Probe Y) (x : ∀ i, Y i) (r : ℝ) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, r < ε → ∀ᶠ i in F, |q n i (x i)| ≤ ε

theorem diagonal {n : Ω → ℕ} (hn : Tendsto n F atTop) (raw : X → ∀ i, Y i)
    (cost : (i : Ω) → Y i → Y i → ℝ) (a b : Probe Y)
    (hc : ∀ {x y}, L.edge x y → Tendsto (fun i => cost i (raw x i) (raw y i)) F (𝓝 0))
    (ha : ∀ {x r}, L.lo x r → Tests F a (raw x) r)
    (hb : ∀ {x r}, L.hi x r → Tests F b (raw x) r) :
    ∃ z : ℤ → ∀ i, Y i,
      (∀ j, Tendsto (fun i => cost i (z j i) (z (j+1) i)) F (𝓝 0)) ∧
      (∀ k, Tendsto (fun i => a k i (z 0 i)) F (𝓝 0)) ∧
      (∀ k, Tendsto (fun i => b k i (z 1 i)) F (𝓝 0)) := by
  classical
  choose x chain p q using fun k => L.reach k k (tol k / 2) (half_pos (tol_pos k))
  let P (k : ℕ) (i : Ω) :=
    (∀ j ∈ Finset.Icc (-(k:ℤ)) k,
      |cost i (raw (x k j) i) (raw (x k (j+1)) i)| ≤ tol k) ∧
    ∀ l ∈ Finset.range (k+1), |a l i (raw (x k 0) i)| ≤ tol k ∧ |b l i (raw (x k 1) i)| ≤ tol k
  have ok (k : ℕ) : ∀ᶠ i in F, P k i := by
    apply Eventually.and
    · apply (eventually_all_finset _).mpr
      intro j hj
      obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj
      have h := (hc (chain k j l u)).abs
      rw [abs_zero] at h
      exact h.eventually (ge_mem_nhds (tol_pos k))
    · apply (eventually_all_finset _).mpr
      intro j _
      exact (ha (p k) j _ (half_lt_self (tol_pos k))).and (hb (q k) j _ (half_lt_self (tol_pos k)))
  obtain ⟨f, hf, he⟩ := fit hn P ok
  refine ⟨fun j i => raw (x (f i) j) i, ?_, ?_, ?_⟩
  · intro j
    apply zero_of_bound hf
    filter_upwards [he, hf.eventually (eventually_ge_atTop j.natAbs)] with i hi hj
    exact hi.1 j (Finset.mem_Icc.mpr (by omega))
  · intro k
    apply zero_of_bound hf
    filter_upwards [he, hf.eventually (eventually_ge_atTop k)] with i hi hj
    exact (hi.2 k (Finset.mem_range.mpr (by omega))).1
  · intro k
    apply zero_of_bound hf
    filter_upwards [he, hf.eventually (eventually_ge_atTop k)] with i hi hj
    exact (hi.2 k (Finset.mem_range.mpr (by omega))).2

end AbsoluteHodge.Bridge.PP.Ladder
