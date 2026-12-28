module
public import Bridge.SeedPane

/-! The whole band is partitioned before asking for the simultaneous
comparison. The list works for every label operator and every input. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence Schanuel.MovingFlags
open PeriodBounds PeriodBounds.LimitStates PeriodBounds.ArithmeticOrbits
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet Topology
attribute [local instance] binary
variable {S : Scale ℕ} {K : LogScale S.U} {l r ε : ℝ} {H : ℕ → Region}

theorem depth_ge_len (tr : S.Trace K) (h : S.Box H l r) (hw : r - l < ε) :
    ∀ᶠ n in S.U, (H n).len ≤ depth ε (K.height n) := by
  filter_upwards [h.tendsto_len.eventually (gt_mem_nhds hw)] with n hn
  change S.weight n * ((H n).len * Real.log 2) < ε at hn
  rw [tr.weight,inv_mul_lt_iff₀ (tr.log_pos n)] at hn
  apply Nat.le_floor
  rw [Real.logb,← mul_div_assoc,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact (hn.trans_eq (mul_comm ..)).le

structure DigitCuts (S : Scale ℕ) (H : ℕ → Region) [S.Brief H] (m : ℕ → ℕ) where
  D : Type
  [finite : Fintype D]
  L : D → ℕ → Region
  [brief : ∀ d, S.Brief (L d)]
  sub (d : D) (n : ℕ) : L d n ≤ H n
  small (d : D) : ∀ᶠ n in S.U, (L d n).len ≤ m n
  total {I : Type} [Fintype I] (C : LabelOperators S) (X : C.Obj (fun n => CTag I (H n))) :
    C.size X = ∑ d, C.size (C.pane (L d) X)

attribute [instance] DigitCuts.finite DigitCuts.brief

variable [S.Brief H] {m : ℕ → ℕ}

def DigitCuts.single (h : ∀ᶠ n in S.U, (H n).len ≤ m n) : DigitCuts S H m where
  D := Unit
  L _ := H
  sub _ _ := le_rfl
  small _ := h
  total := by
    intro I _ C X
    rw [Fintype.sum_unique]
    exact congrArg C.size (C.window_self (X := fun n _ => H n) X).symm

def DigitCuts.cons (c : ℕ → ℤ) (h : ∀ᶠ n in S.U, ((H n).low (c n)).len ≤ m n)
    (a : DigitCuts S (fun n => (H n).high (c n)) m) : DigitCuts S H m where
  D := Option a.D
  L := fun d => d.elim (fun n => (H n).low (c n)) a.L
  brief := by
    intro d
    cases d with
    | none => exact inferInstanceAs (S.Brief (fun n => (H n).low (c n)))
    | some d => exact a.brief d
  sub := by
    rintro (_|d) n
    · exact Region.low_le ..
    · exact (a.sub d n).trans (Region.high_le ..)
  small := by
    rintro (_|d)
    · exact h
    · exact a.small d
  total := by
    intro I _ C X
    rw [Fintype.sum_option]
    refine (C.size_cut (X := fun n _ => H n) (fun n _ => c n) X).symm.trans ?_
    congr 1
    refine (a.total (I := I) C (C.pane (fun n => (H n).high (c n)) X)).trans ?_
    apply Finset.sum_congr rfl
    intro d _
    exact congrArg C.size (C.window_window (X := fun n _ => H n)
      (Y := fun n _ => (H n).high (c n)) (Z := fun n _ => a.L d n)
      (.of_forall fun _ _ => Region.high_le ..) (.of_forall fun n _ => a.sub d n) X)

theorem digitCuts (tr : S.Trace K) (h : S.Box H l r) (he : 0 < ε) :
    Nonempty (DigitCuts S H (fun n => depth ε (K.height n))) := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((r-l)/(ε/2))
  have hw := (div_lt_iff₀ (half_pos he)).mp ha
  clear ha
  induction a generalizing H l with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hw
    exact ⟨.single (depth_ge_len tr h (hw.trans he))⟩
  | succ a ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hw
    by_cases hs : r-l < ε
    · exact ⟨.single (depth_ge_len tr h hs)⟩
    have pos := tr.place_at (l + ε/2)
    have hh := h.high pos
    have hl := h.low pos
    rw [min_eq_right (by linarith : l + ε/2 ≤ r),max_eq_right (by linarith : l ≤ l + ε/2)] at hh hl
    obtain ⟨b⟩ := ih hh (by linarith)
    exact ⟨.cons _ (depth_ge_len tr hl (by linarith)) b⟩

end AbsoluteHodge.Bridge
