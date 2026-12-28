module
public import Bridge.OrbitFramePortal

/-! Lower estimate for an actual marked packet score. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows PeriodBounds.HodgeBounds
open scoped Alphabet
variable [Digit] {W : Hall} {n I : Type} [Fintype n] [DecidableEq n]
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {b : ℕ → MarkedOrbitBranch W I}
    {i : I} {p : ∀ j, Pick (b j).leaf i} {X : Screen W n} {e : n → ℤ} {G : Filtration n}

theorem Accurate.score_valid (h : Accurate K (fun j => (b j).plays (p j))) (hx : X.Fits N) :
    (X.score S b p).pack.Valid N := by
  have hf := h.close.eventually hx
  have ha : Fits N (fuse S.U (fun j => X.F ((b j).plays (p j)))) :=
    fuse_fits (hf.mono fun _ h' => h'.1)
  have hd : Fits N (fuse S.U (fun j => X.G ((b j).plays (p j)))) :=
    fuse_fits (hf.mono fun _ h' => h'.2)
  intro r
  fin_cases r
  · exact ha
  · exact hd
  · exact hd

theorem Accurate.score_nearby (h : Accurate K (fun j => (b j).plays (p j)))
    (ha : X.F W.zero = active e) (hg : X.G W.zero = G)
    (mf : Moves X.F) (mg : Moves X.G) (ξ : Splits) {D : ℝ} (hd : 0 < D) (r : Fin 3) :
    Nearby K ξ D r ((base S.U e G).flag r) ((X.score S b p).pack.flag r) := by
  have h1 := h.nearby mf ξ r hd
  have h2 := h.nearby mg ξ r hd
  rw [ha] at h1
  rw [hg] at h2
  fin_cases r
  · exact h1
  · exact h2
  · exact h2

variable [Arena.Facts] {q : ℕ} [NeZero q] {B : ℕ → Matrix (Fin q) n ℤ}
    {π : Proj n q} {L : Lift n q} {A : Pairing n}
    {H : ℕ → Region} [S.Brief H] {l r : ℝ}
local notation "Z" => ℤ_[Digit.val]

theorem Normal.lower_screen (h : Normal K.height B G π L) (hu : (S.U : Filter ℕ) ≤ atTop)
    (hg : A.Pure G) (h0 : ∀ j, B j 0 = e) (t : Tint S K N)
    (hn : 1 ≤ N) (ha : A.L ≤ N) (hbox : S.Box H l r)
    (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r)
    (hx : X.Fits N) (hw : X.wt = 0) (hF : X.F W.zero = active e) (hG : X.G W.zero = G)
    (mf : Moves X.F) (mg : Moves X.G)
    (p : ∀ j, Pick (b j).leaf i)
    (hz : Accurate K (fun j => (b j).plays (p j)))
    (T : ℕ → Matrix (Fin q) n Z) (hf : ∀ j, ∃ U : Matrix (Fin q) (Fin q) Z,
      (B j).map (Int.cast : ℤ → Z) = U * (T j * (X.ρ ((b j).jump (p j)))⁻¹.val)) :
    2 * q * r + 2 * t.L.ηs * ((q:ℝ)-1) ≤
      t.C.size (t.C.back (fun j => copP (H j) (T j)ᵀ) (t.reading (X.score S b p) H)) := by
  obtain ⟨D,hD⟩ := exists_gt (max t.c 0)
  exact h.lower_nearby hu hg h0 t hn ha hbox hl hr (X.score S b p) T hf
    (hz.score_valid hx) hw ((le_max_left ..).trans_lt hD)
    (hz.score_nearby hF hG mf mg t.ξ ((le_max_right ..).trans_lt hD))

end AbsoluteHodge.Bridge.OrbitFrame
