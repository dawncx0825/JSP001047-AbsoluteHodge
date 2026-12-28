module
public import Bridge.OrbitFrameLower

/-! The lower bound in the reference coordinates of a packet reading.
The factorization is over the integral digit ring, not its fraction field. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.FlagInterpolation PeriodBounds.LimitStates
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
variable [Digit] {S : Scale ℕ} {K : LogScale S.U} {N : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] {H : ℕ → Region} [S.Brief H] {l r : ℝ}
local notation "Z" => ℤ_[Digit.val]

theorem size_back_le (C : LabelOperators S) {X Y : ℕ → Type}
    [∀ j, Alphabet (X j)] [∀ j, AddCommGroup (X j)] [S.Narrow X]
    [∀ j, Alphabet (Y j)] [∀ j, AddCommGroup (Y j)] [S.Narrow Y]
    (f : ∀ j, X j →+ Y j) (b : C.Obj Y) : C.size (C.back f b) ≤ C.size b := by
  have he := C.size_exchange f ⊥ b
  rw [bot_sup_eq,C.size_bot,zero_add] at he
  exact (le_add_of_nonneg_left (C.size_nonneg _)).trans_eq he

theorem run_back (C : LabelOperators S) {X Y : ℕ → Type}
    [∀ j, Alphabet (X j)] [∀ j, AddCommGroup (X j)] [S.Narrow X]
    [∀ j, Alphabet (Y j)] [∀ j, AddCommGroup (Y j)] [S.Narrow Y]
    (f : ∀ j, X j ≃+ Y j) (a : C.Obj X) :
    C.run f a = C.back (fun j => (f j).symm.toAddMonoidHom) a := by
  symm
  apply C.eq_of_size_le (C.back_le_iff.mpr (C.arrow_run_symm f a))
  rw [C.size_run,C.size_back_surjective]
  exact Eventually.of_forall fun j => (f j).symm.surjective

variable [Arena.Facts] {q : ℕ}

theorem back_reading (t : Tint S K N) (x : Score S n) (H : ℕ → Region) [S.Brief H]
    (T : ℕ → Matrix (Fin q) n Z) :
    t.C.back (fun j => copP (H j) (T j)ᵀ) (t.reading x H) =
      t.C.back (fun j => copP (H j) (T j * (x.g j)⁻¹.val)ᵀ) (t.obj H x.pack) := by
  rw [Tint.reading,run_back,← t.C.back_comp]
  simp_rw [relay_symm,Matrix.transpose_mul,copP_mul]

theorem compare_reading (t : Tint S K N) (x : Score S n) (H : ℕ → Region) [S.Brief H]
    {B : ℕ → Matrix (Fin q) n ℤ} (T : ℕ → Matrix (Fin q) n Z)
    (hf : ∀ j, ∃ U : Matrix (Fin q) (Fin q) Z,
      (B j).map (Int.cast : ℤ → Z) = U * (T j * (x.g j)⁻¹.val)) :
    t.C.size (t.C.back (fun j => copZ (H j) (B j)ᵀ) (t.obj H x.pack)) ≤
      t.C.size (t.C.back (fun j => copP (H j) (T j)ᵀ) (t.reading x H)) := by
  choose U hu using hf
  have he (j : ℕ) : copZ (H j) (B j)ᵀ =
      (copP (H j) (T j * (x.g j)⁻¹.val)ᵀ).comp (copP (H j) (U j)ᵀ) := by
    rw [← copP_int]
    change copP (H j) ((B j).map (Int.cast : ℤ → Z))ᵀ = _
    rw [hu,Matrix.transpose_mul,copP_mul]
  rw [back_reading]
  simp_rw [he]
  rw [t.C.back_comp]
  exact size_back_le _ _ _

variable [NeZero q] {B : ℕ → Matrix (Fin q) n ℤ}
    {G : Filtration n} {π : Proj n q} {L : Lift n q} {e : n → ℤ} {A : Pairing n}

theorem Normal.lower_reading (h : Normal K.height B G π L) (hu : (S.U : Filter ℕ) ≤ atTop)
    (hg : A.Pure G) (h0 : ∀ j, B j 0 = e) (t : Tint S K N)
    (hn : 1 ≤ N) (ha : A.L ≤ N) (hbox : S.Box H l r)
    (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r)
    (x : Score S n) (T : ℕ → Matrix (Fin q) n Z)
    (hf : ∀ j, ∃ U : Matrix (Fin q) (Fin q) Z,
      (B j).map (Int.cast : ℤ → Z) = U * (T j * (x.g j)⁻¹.val))
    (hy : t.obj H (source S.U e A.L G π L) ≤ t.obj H x.pack) :
    2 * q * r + 2 * t.L.ηs * ((q:ℝ)-1) ≤
      t.C.size (t.C.back (fun j => copP (H j) (T j)ᵀ) (t.reading x H)) :=
  (h.lower hu hg h0 t hn ha hbox hl hr hy).trans (compare_reading t x H T hf)

end AbsoluteHodge.Bridge.OrbitFrame
