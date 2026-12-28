module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The last step in the packet argument of Section 4 of the paper.
The estimates on the packet sizes are inputs. A uniform error is
allowed in the lower bound, the joint test and the individual caps.
The coordinate 1 removes the scalar ambiguity of a rank-one orbit. -/

@[expose] public noncomputable section
namespace AbsoluteHodge
open Module Submodule Set

/-- One simultaneous family of tests, with q rows and m graded intervals.
All comparisons refer to the same quotient size and the same packets. -/
structure Tests (q m : ℕ) where
  R : ℝ
  η : ℝ
  err : ℝ
  quotient : ℝ
  pushed : Fin q → ℝ
  original : Fin q → Fin m → ℝ
  translated : Fin q → Fin m → ℝ
  positive : 0 < η
  small : 0 ≤ err ∧ 4 * err < η
  lower : 2 * R * q + 2 * η * ((q : ℝ) - 1) ≤ quotient + err
  joint : quotient ≤ (∑ i, ∑ j, original i j) + err
  transport : ∀ i j, original i j = translated i j
  graded : ∀ i, (∑ j, translated i j) ≤ pushed i
  line : ∀ i, pushed i ≤ 2 * R + err

theorem Tests.rank_le_one {q m : ℕ} (T : Tests q m) : q ≤ 1 := by
  have hs : (∑ i, ∑ j, T.original i j) ≤ (q : ℝ) * (2 * T.R + T.err) := by
    calc
      _ ≤ ∑ _i : Fin q, (2 * T.R + T.err) := by
        apply Finset.sum_le_sum
        intro i _
        simp_rw [T.transport]
        exact (T.graded i).trans (T.line i)
      _ = _ := by simp [mul_add]
  by_contra! h
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast h
  have e := T.small
  have hl : 0 ≤ (T.η - 4 * T.err) * ((q : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hq' := mul_nonneg e.1 (sub_nonneg.mpr hq)
  nlinarith [T.lower,T.joint,T.positive]

variable {n : Type} [Fintype n]

def markedRow (v : n → ℤ) : ℚ_[2] × (n → ℚ_[2]) := (1, fun i => v i)

def rowSpace (S : Set (n → ℤ)) := Submodule.span ℚ_[2] (markedRow '' S)

theorem marked_rows_equal {S : Set (n → ℤ)} {v w : n → ℤ} (hv : v ∈ S) (hw : w ∈ S)
    (hd : finrank ℚ_[2] (rowSpace S) ≤ 1) : v = w := by
  have hne : markedRow v ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hin : ℚ_[2] ∙ markedRow v ≤ rowSpace S :=
    Submodule.span_le.mpr (singleton_subset_iff.mpr (subset_span ⟨v,hv,rfl⟩))
  have he := Submodule.eq_of_le_of_finrank_le hin (by
    rw [finrank_span_singleton hne]; exact hd)
  have hm : markedRow w ∈ ℚ_[2] ∙ markedRow v :=
    he.symm ▸ (show markedRow w ∈ rowSpace S from subset_span ⟨w,hw,rfl⟩)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  have ha' : a = 1 := by simpa [markedRow] using congrArg Prod.fst ha
  rw [ha',one_smul] at ha
  exact funext fun i => Int.cast_injective (α := ℚ_[2]) (congrFun (congrArg Prod.snd ha) i)

end AbsoluteHodge
