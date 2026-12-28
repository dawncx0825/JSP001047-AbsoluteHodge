module
public import Bridge.K1Seen

/-! The replica dimension of a row has exactly the right normalization.
All coefficient tests for the resulting diagram reduce to its input gates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating
open scoped Alphabet

variable {k : ℝ} {n : ℕ} {M : ℕ → Reg ℕ}

theorem page_capacity [Digit] (hk : 1 ≤ k)
    (mode : Crew VolumeComparison.tick atTop k (signal k n) 1 (M n)) :
    Capacity (counter k M n) n := by
  refine ⟨?_,mode⟩
  intro X _ B h
  refine Eventually.of_forall fun b => ?_
  change VolumeComparison.tick b ^ 2 * Real.log (Fintype.card (rowReg (pageLen Nat.succ n) X b)) ≤
    B * (signal k n / k)^2
  rw [tick_sq,card_rowReg,Nat.cast_pow,Real.log_pow,div_pow,signal_sq hk]
  have hp := zero_lt_one.trans_le hk
  have pos : (0:ℝ) < (b.succ:ℝ) := by positivity
  rw [pageLen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ = 2^n * width X := by
      change _ = 2^n * Real.log (Nat.card X : ℝ)
      field_simp
    _ ≤ 2^n * (B * Real.log k) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

variable [Digit] {K : Type} [Field K] {ℓ : PrescribedBranch K}
    {P : SeedTable} {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {Y : Type} [Alphabet Y] [AddCommGroup Y] {d : SeedPreparation P Y}
    {q : Probe Y} {J t : ℝ} {N : ℕ}

theorem rated {σ : K →+* ℂ} {u : Filter ℕ}
    (h : ∀ᶠ b in u, ∀ z, ℓ.Sturdy σ (VolumeComparison.tick b) (N * signal k n) (g n z b)) :
    (job ℓ g d q J t n).Rated k n N σ u := by
  filter_upwards [h] with b hb
  exact render_all hb

section
variable {B : Type} [Finite B] {ι : B → Type} [∀ z, Finite (ι z)]
    {A : ℕ} {R : B → ℕ → Type} {p : Plan R A}
    {m : SampleProduct ι R Y} {u : Invoice ι A}
    {a : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}

theorem setup [NumberField K] {X : ℝ} (hu : u.Signed) (ready : Ready k m p)
    (mode : Crew VolumeComparison.tick atTop k (signal k n) 1 (M n))
    (reserve : large N u.recipe J t u.budget)
    (depth : ∀ b, 0 < ℓ.S b)
    (budget : ∀ᶠ b in atTop, ∃ s : VolumeComparison.Puiseux.GrowthBudget K ℓ.e,
      (∀ z, s.Carries (a n z b)) ∧ VolumeComparison.tick b * s.pit ℓ.S ≤ N * signal k n ∧
      1/k + s.delta (VolumeComparison.tick b) (signal k n) ℓ.S ≤ X) :
    (job ℓ a (u.order k m p) q J t n).Setup k n N X := by
  obtain ⟨eq,width⟩ := hu k m p ready
  rw [← eq] at reserve
  refine ⟨render_form (zero_lt_one.trans_le ready.one) (page_capacity ready.one mode)
    reserve width,depth,?_⟩
  filter_upwards [budget] with b hb
  obtain ⟨s,hs,rest⟩ := hb
  exact ⟨s,render_all hs,rest⟩

end
end AbsoluteHodge.Bridge.K1
