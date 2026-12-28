module
public import Bridge.SeedRank

/-! A failure of row fixation forces actual low integral frames of fixed rank.  -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix Module OAI.NumberTheory.Transcendence AbsoluteHodge.Isolate
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds OrbitMinor
attribute [local instance] binary
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {I : Type} [Fintype I] [DecidableEq I]
local notation "F" => ℚ_[2]

theorem fixed_subsequence (d : ℕ → ℕ) {b : ℕ} (hb : ∀ k, d k ≤ b)
    (h : ∃ᶠ k in atTop, 1 < d k) :
    ∃ (q : ℕ) (φ : ℕ → ℕ), 1 < q ∧ q ≤ b ∧ StrictMono φ ∧ ∀ i, d (φ i) = q := by
  have hh : ∃ᶠ k in atTop, ∃ q ∈ Finset.range (b+1), 1 < q ∧ d k = q :=
    h.mono fun k hk => ⟨d k,Finset.mem_range.mpr (Nat.lt_succ_of_le (hb k)),hk,rfl⟩
  obtain ⟨q,hq,hf⟩ := (frequently_exists_finset _).mp hh
  choose f hs he using frequently_atTop'.mp hf
  let φ := fun k : ℕ => f ((f^[k]) 0)
  refine ⟨q,φ,(he 0).1,Nat.le_of_lt_succ (Finset.mem_range.mp hq),
    strictMono_nat_of_lt_succ (fun i => ?_),fun _ => (he _).2⟩
  simp only [φ,Function.iterate_succ_apply']
  exact hs _

theorem bad_frames (ho : FullOrbitBound) [Arena.Facts]
    (Y : Screen W (Option I)) (hY : FullComparisonData Y)
    (ρ : W.Anchor →* GL (Option I) ℤ_[2]) (ht : UnitTwist Y.ρ ρ)
    (h : Trail c k γ α) (v : I → ℤ)
    (hu : ∀ a, (rationalAction ρ a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (bad : ¬ ∀ᶠ i in atTop, ∀ a ∈ arithmetic ρ (c i).pass,
      coords F v ᵥ* a.val = coords F v) :
    ∃ (q : ℕ) (_ : NeZero q) (φ : ℕ → ℕ) (B : ℕ → Matrix (Fin q) (Option I) ℤ),
      1 < q ∧ q ≤ Fintype.card (Option I) ∧ StrictMono φ ∧
      SubpowerNormMatrix atTop (k.k ∘ φ) B ∧
      ∀ i, GoodRows (pullbackRepHom (c (φ i)).pass ρ) (mark v) (B i) ∧
        finrank F (fieldSpan (orbit (pullbackRepHom (c (φ i)).pass ρ) (mark v))) = q := by
  let τ := fun i => pullbackRepHom (c i).pass ρ
  let D := fun i => fieldSpan (orbit (τ i) (mark v))
  have hf : ∃ᶠ i in atTop, 1 < finrank F (D i) := by
    intro h'
    exact bad (h'.mono fun i hi => fixed_rank_one _ v hu (not_lt.mp hi))
  have bd (i) : finrank F (D i) ≤ Fintype.card (Option I) := by
    simpa using (D i).finrank_le
  obtain ⟨q,φ,hq,hb,hφ,hr⟩ := fixed_subsequence _ bd hf
  have : NeZero q := ⟨by omega⟩
  have he : mark v ≠ 0 := fun e => one_ne_zero (congrFun e none)
  obtain ⟨N,B,hs,hB⟩ := from_cert_tail τ he k.grows
    (untwisted_dual_cert ho Y hY ρ ht h) hφ hr
  exact ⟨q,this,fun i => φ (N+i),B,hq,hb,fun _ _ hij => hφ (Nat.add_lt_add_left hij N),hs,
    fun i => ⟨hB i,hr _⟩⟩

end AbsoluteHodge.Bridge
