module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Bounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ProductInequalities
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-! Turn approximate relations over a fixed separated tuple into a seed.
All coordinates use one common tail. The tuple and its prescribed ordering
are unchanged. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedFactor
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Heights Filter MvPolynomial

variable {ι σ F : Type} [NormedField F] {s : Stage}
  {x : ι → F} {idx : σ → ι} {κ : ℝ}

private theorem selected_irreducible (j : σ) :
    Irreducible (X none - X (some j) : MvPolynomial (Option σ) ℤ) := by
  rw [← MulEquiv.irreducible_iff (optionEquivLeft ℤ σ),map_sub,
    optionEquivLeft_X_none,optionEquivLeft_X_some]
  exact Polynomial.irreducible_X_sub_C _

private theorem little_sum {u : ι → ℕ → ℝ} (h : ∀ i, s.Little (u i)) (t : Finset ι) :
    s.Little (fun n => ∑ i ∈ t, u i n) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using s.little_const (0:ℝ)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable [Fintype σ] [Fintype ι]

omit [Fintype ι] in
private theorem choose_one (rep : Replace)
    {sep : ∀ {δ : Type}, Stage → (δ → F) → Prop}
    (strike : Strike F sep) (base : sep s (x ∘ idx)) (hinj : Function.Injective idx)
    (hh : ∀ i ∉ Set.range idx, ∃ P, Haze s (fun j => Option.elim j (x i) (x ∘ idx)) P)
    (i : ι) :
    ∃ Q : ℕ → MvPolynomial (Option σ) ℤ,
      (∀ j, idx j = i → ∀ n, Q n = X none - X (some j)) ∧
      Haze s (fun j => Option.elim j (x i) (x ∘ idx)) Q ∧
      ∀ᶠ n in atTop, Irreducible (Q n) ∧ 0 < degT (Q n) := by
  by_cases hi : i ∈ Set.range idx
  · obtain ⟨j,rfl⟩ := hi
    refine ⟨fun _ => X none - X (some j),?_,⟨fun _ => (selected_irreducible j).ne_zero,
      s.little_const _,?_⟩,Eventually.of_forall fun _ => ⟨selected_irreducible j,?_⟩⟩
    · intro l he n
      rw [hinj he]
    · intro t _
      exact Eventually.of_forall fun n => by simp [(Real.exp_pos _).le]
    · rw [degT,map_sub,optionEquivLeft_X_none,optionEquivLeft_X_some,Polynomial.natDegree_X_sub_C]
      exact Nat.zero_lt_one
  · obtain ⟨P,hP⟩ := hh i hi
    let t (n : ℕ) := Classical.choice (rep.split (hP.nz n))
    obtain ⟨hdeg,hfac⟩ := strike s _ base (x i)
    obtain ⟨Q,hQ,hq⟩ := hfac hP t
    refine ⟨Q,fun j e => (hi ⟨j,e⟩).elim,hQ,?_⟩
    filter_upwards [hq,hdeg hQ] with n hn hd
    obtain ⟨j,hj⟩ := hn
    exact ⟨hj ▸ (t n).irr j,hd⟩

theorem shift_strict (N : ℕ) : StrictMono (fun n : ℕ => N+n) :=
  fun _ _ h => Nat.add_lt_add_left h N

/-- The seed can be taken on a literal tail, with no subsequent extraction. -/
theorem after (rep : Replace)
    {sep : ∀ {δ : Type}, Stage → (δ → F) → Prop}
    (strike : Strike F sep) (base : sep s (x ∘ idx)) (hinj : Function.Injective idx)
    (hk : κ ∈ Set.Ioo (0:ℝ) 1)
    (hs : ∀ n, Separates (x ∘ idx) κ (s.k n))
    (hh : ∀ i ∉ Set.range idx, ∃ P, Haze s (fun j => Option.elim j (x i) (x ∘ idx)) P) :
    ∃ (N : ℕ) (e : ℕ → Equations idx), Seed (subStage s _ (shift_strict N)) x κ e := by
  choose Q sel hz fresh using choose_one rep strike base hinj hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr fresh)
  let e (n : ℕ) : Equations idx :=
    ⟨fun i => Q i (N+n),fun j => sel (idx j) j rfl (N+n)⟩
  let ht := (shift_strict N).tendsto_atTop
  refine ⟨N,e,hinj,hk,fun n => hs (N+n),?_,fun n => hN (N+n) (Nat.le_add_right _ _),
    fun i => (hz i).faint.reindex ht⟩
  let u (i : ι) (n : ℕ) := weight (Q i n)
  have hu : ∀ i, s.Little (u i) := fun i => (hz i).little
  refine ⟨_,(little_sum hu Finset.univ).reindex ht,?_⟩
  intro n i
  apply sizeBound_iff.mpr
  exact Finset.single_le_sum (f := fun i => u i (N+n))
    (fun i _ => weight_nonneg _) (Finset.mem_univ i)

theorem arch (rep : Replace) {s : Stage} {x : ι → ℂ} {idx : σ → ι} {κ : ℝ}
    (hinj : Function.Injective idx) (hk : κ ∈ Set.Ioo (0:ℝ) 1)
    (hd : s.Dyadic) (hm : StrictMono s.k)
    (hs : ∀ n, Separates (x ∘ idx) κ (s.k n))
    (hh : ∀ i ∉ Set.range idx, ∃ P, Haze s (fun j => Option.elim j (x i) (x ∘ idx)) P) :
    ∃ s' : Stage, s'.Dyadic ∧ StrictMono s'.k ∧ ∃ e : ℕ → Equations idx, Seed s' x κ e := by
  have crisp : Crisp s (x ∘ idx) := ⟨κ,hk.1,Eventually.of_forall hs⟩
  obtain ⟨N,e,h⟩ := after rep (sep := Crisp) rep.arch crisp hinj hk hs hh
  exact ⟨subStage s _ (shift_strict N),fun n => hd (N+n),hm.comp (shift_strict N),e,h⟩

end AbsoluteHodge.Bridge.SeedFactor
