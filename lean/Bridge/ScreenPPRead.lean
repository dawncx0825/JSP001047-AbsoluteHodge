module
public import Bridge.ScreenPPCompile

/-! Reduction of arbitrary finite test lists to the geometric input for a single
read and simultaneous matching of the resulting diagram lists. -/
@[expose] public noncomputable section

namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags OAI.NumberTheory.Transcendence.Schanuel.CAT
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open scoped Alphabet
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

variable [Digit] [Arena.Facts] {S : Scale ℕ} {k : LogScale S.U}
    {J : Type} {I : J → Type} [∀ j, Finite (I j)] {R : ℕ → J → ℕ → Type}
    {Γ : Type 2} {L : Lineup S k I R Γ}
    {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]

variable {B : Type} {n : B → Type} [∀ j, Fintype (n j)]

structure Reading (L : Lineup S k I R Γ) (n : B → Type) [∀ j, Fintype (n j)] where
  read (j : B) (K : ℕ → Region) [S.Brief K] (g : Γ) :
    (L.C g).Obj (fun i => CTag (n j) (K i))
  post (j : B) (K : ℕ → Region) [S.Brief K] {l r : ℝ} :
    S.Box K l r → L.Post (read j K)

variable (t : Reading L n)

def Reading.table (g : Γ) : Table S n where
  C := L.C g
  read j K := t.read j K g

lemma Reading.face {a : ∀ w : Table S n, w.C.Obj X} (h : ScalarFaces X a) :
    L.Post (fun g => a (t.table g)) := by
  cases h with
  | cold h => exact .base (Lineup.after_of_constant (.base (.cold h)))
  | hot h => exact .base (Lineup.after_of_constant (.base (.hot h)))
  | read j box => exact t.post j _ box

lemma Reading.compile (tr : S.Trace k) {q : Table S n → ℝ} (h : Measurement q)
    {f : HodgeBounds.Format} {α : ℝ} (valid : f.Valid α)
    {e : ℕ → ℝ} (he : ∀ i, e i ∈ Set.Icc f.βlo f.βhi) :
    ∃ s : Shelf I R, s.fmt.C = f.C ∧ s.Valid S.U k.height α ∧
      L.Checks e (fun g => q (t.table g)) s := by
  cases h with
  | @size Y _ _ _ a ha =>
    have post : L.Post (fun g => a (t.table g)) := by
      obtain ⟨T,U,r,hr,P,hP⟩ := ha
      exact ((PP.packPi (fun i => t.face (hr i))).lift P).congr (fun g => (hP (t.table g)).symm)
    exact translation.compile tr post valid he

lemma Reading.compile_list (tr : S.Trace k) {D : Type} (q : D → Table S n → ℝ)
    (h : ∀ d, Measurement (q d)) {f : HodgeBounds.Format} {α : ℝ} (valid : f.Valid α)
    {e : ℕ → ℝ} (he : ∀ i, e i ∈ Set.Icc f.βlo f.βhi) :
    ∃ s : D → Shelf I R, (∀ d, (s d).fmt.C = f.C) ∧ (∀ d, (s d).Valid S.U k.height α) ∧
      ∀ g g' {bound ix : ℕ → ℕ}, (∀ᶠ i in S.U, ix i < bound i) →
        L.β g = e ∘ ix → L.β g' = e ∘ ix →
        (∀ d, (s d).Agrees S.U L.t.width k.height bound (L.song g) (L.song g')) →
        ∀ d, q d (t.table g) = q d (t.table g') := by
  choose s hs vs cs using fun d => t.compile tr (h d) valid he
  exact ⟨s,hs,vs,fun g g' _ _ hi hg hg' m d => cs d g g' hi hg hg' (m d)⟩

end AbsoluteHodge.Bridge.PP
