module
public import Bridge.K1SlotControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Chop

/-! The number of columns bounds all slot amplitudes. The proof gives
the common amplitude before the tolerance or the mode count is chosen. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Circuit Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet

variable [Digit] {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N} {k J T : ℝ} {z : B × Fin N}

def panelWidth (ι : B → Type) (N : ℕ) : ℝ :=
  ∑ b, (Nat.card (ι b × Bool) : ℝ) * N * Real.log Digit.val

def panelAmp (ι : B → Type) (N : ℕ) (J T : ℝ) : ℝ :=
  √((J+T)^2 * panelWidth ι N)

omit [Digit] in
private lemma width_pair {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    width (X × Y) = width X + width Y := by
  unfold width
  rw [Nat.card_prod,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

lemma panel_width (hk : 1 < k) (fit : p.Fits k) (z : B × Fin N) :
    width (p.M ι z) ≤ panelWidth ι N * Real.log k := by
  have hd := Real.log_nonneg (Nat.one_le_cast.mpr Digit.prime.pos : (1:ℝ) ≤ Digit.val)
  have localBound : (Nat.card (ι z.1 × Bool) : ℝ)*N*Real.log Digit.val ≤ panelWidth ι N :=
    Finset.single_le_sum (f := fun b => (Nat.card (ι b × Bool) : ℝ)*N*Real.log Digit.val)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  rw [Plan.M,panel,Region.width_columns]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right localBound (Real.log_pos hk).le)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fit z)
    (Nat.cast_nonneg _)) hd).trans_eq (by ring)

def RoomForShot (ι : B → Type) (N : ℕ) (J T : ℝ) (D : ℕ) : Prop :=
  2 * panelWidth ι N + 1 ≤ D ∧
  (face (.shot 0 (blaze J (J+T)))).depth ≤ D ∧
  (face (.shot 0 (blaze J (J+T)))).bound ≤ D

lemma eventually_room (ι : B → Type) (N : ℕ) (J T : ℝ) :
    ∀ᶠ D in atTop, RoomForShot ι N J T D := by
  unfold RoomForShot
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).and
    ((eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)))

variable [OriginalSpaceLaws] {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {song : Spin → BlockStates ι R c.fuel.A}

local notation "study" => slotStudy ℓ σ g I song J T z

lemma amp_bound (hJ : 0 ≤ J) (hT : 0 ≤ T) (fit : p.Fits k) (n : ℕ) :
    (study).amp n ≤ panelAmp ι N J T := by
  have hk : 1 < k := one_lt_two.trans_le c.large
  have hl := Real.log_pos hk
  have w : width (study).L + width (study).H ≤ panelWidth ι N * Real.log k := by
    rw [← width_pair,← width_congr (study).partition]
    exact panel_width hk fit z
  apply Real.le_sqrt_of_sq_le
  rw [((study).ruler hk hJ (add_nonneg hJ hT)).amp,show c.fuel.k = k from rfl,
    div_le_iff₀ hl]
  have js := pow_le_pow_left₀ hJ (le_add_of_nonneg_right hT) 2
  change J^2*width (study).L + (J+T)^2*width (study).H ≤ _
  linarith only [mul_le_mul_of_nonneg_right js (width_nonneg (study).L),
    mul_le_mul_of_nonneg_left w (sq_nonneg (J+T))]

set_option maxHeartbeats 760000 in
theorem sector_of_casts {D : ℕ} {h : ℝ} {P : ℕ → ∀ X : Reg ℕ, Fleet Bool K X → Prop}
    (hJ : 0 ≤ J) (hT : 0 ≤ T) (pos : 0 < h) (fit : p.Fits k)
    (room : RoomForShot ι N J T D)
    (crew : ∀ n, Crew VolumeComparison.tick atTop k (signal k n) 1 (M n))
    (basic : ∀ n z, P n _ (g n z))
    (rev : ∀ ε : ℝ, 0 < ε → ∃ ρ > (0 : ℝ), ∀ n,
      Jet.Reverb D ε ρ (signal k n) ℓ σ c.pod (P n))
    (steady : ∀ θ, ∀ᶠ b in I.season.L,
      (study).Steady (tolerance (panelAmp ι N J T) h) b θ)
    (mean : ∀ᶠ n in atTop, ∀ x, 2 * ((study).amp n)^2 ≤
      (∫ w, (study).diag n (pair x w)^2 ∂circleMeasure) + h) :
    SectorTest (study) (panelAmp ι N J T) h := by
  have hk : 1 < k := one_lt_two.trans_le c.large
  refine sector_of_modulus hk hJ (add_nonneg hJ hT) pos (amp_bound hJ hT fit)
    (shot_uniform hJ hT crew basic rev _ ?_ room.1 room.2.1 room.2.2) steady mean
  rw [width_prod]
  linarith only [panel_width (ι := ι) hk fit z]

end AbsoluteHodge.Bridge.K1
