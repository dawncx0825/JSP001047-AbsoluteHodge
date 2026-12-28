module
public import Bridge.K1Norm
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison

/-! From the H-norm estimate on a real packet grid to Standard for the
ambient band displayed by the geometric deposits. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open LimitStates Filter Schanuel.MovingFlags PP FullBand SchwarzBounds
open scoped Topology Alphabet
attribute [local instance] OriginalSpaceLaws.holds FullBand.Core.holds Arena.Facts.holds
  StateSpace.CoreLaw.holds
variable [Digit] {I : Type} [Fintype I] [DecidableEq I] {B : Batch ℕ}
    {k : LogScale B.U} {t : Therm} {T : Type} [TopologicalSpace T]
    {P : MarkedLines T} {b : MarkedBlock P I}

theorem standard_deposit [B.VanishingBatch] (tr : B.Trace k) {E : ArchChart b} {W : Square B t}
    (pay : ProfileBounds k t (E.deposit W))
    {s : Set T} (hs : IsCompact s) {D : ℝ} {x : ℕ → P.Y}
    (hb : Tendsto (fun j => P.base (x j)) B.U (𝓝ˢ s))
    (ha : ∀ᶠ j in B.U, P.Admits D (k.height j) (x j))
    {A : ComplexBand B t I}
    (shown : BandFamily.Shows (fun j => E.cp W j (x j)) A) :
    Standard A := by
  have hz : B.AtDigit (fun _ => 0) 0 := by simp [OAI.Analysis.Scale.AtDigit]
  have scores {J : ℕ → Region} {l u : ℝ} (box : B.Box J l u) :
      Scored t (A.onBand J) (fun j => Keys I ((J j).low 0)) (fun j => Keys I ((J j).high 0)) :=
    pay.scored tr hs hb ha (K := J) (box.narrow (I × Bool))
      (shown.restrict (fun j => (J j).all (I × Bool)))
  constructor
  · intro J l u box le
    apply (scores box).toProfileInterval.eq_cold
    exact ((box.high hz).span_all (I × Bool)).trans
      (by rw [min_eq_left le,max_eq_right box.le,sub_self,mul_zero])
  · intro J l u box le
    apply (scores box).toProfileInterval.eq_hot
    exact ((box.low hz).span_all (I × Bool)).trans
      (by rw [max_eq_left (min_le_of_right_le le),sub_self,mul_zero])

variable {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {U : Ultrafilter ℕ}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ}
    {free : (U : Filter ℕ) ≤ atTop} {big : ∀ i, 2 ≤ K.height i}
    {G : Choices a U → ∀ j, ChartGrid a K N j}

theorem standard_grid (chosen : Digit.val = 2 ∨ Digit.val = 5) (tr : S.Trace K)
    (gr : Grids free big G) (E : ArchCharts V) (plays : ∀ j, (E j).Plays N)
    (m : Choices a U) (z : Z) (j : V.J)
    {s : Set V.T} (hs : IsCompact s) {D : ℝ} {x : ℕ → (V.f j).P.Y}
    (hb : Tendsto (fun i => (V.f j).P.base (x i)) S.U (𝓝ˢ s))
    (ha : ∀ᶠ i in S.U, (V.f j).P.Admits D (K.height i) (x i))
    {A : ComplexBand ⟨S,(G m z).arch⟩ Therm.front (V.RankI j)}
    (shown : BandFamily.Shows (fun i => (E j).cp (G m z).W i (x i)) A) :
    Standard A :=
  standard_deposit tr (survey_profile chosen tr gr E plays m z j) hs hb ha shown

#print axioms standard_grid
end AbsoluteHodge.Bridge.K1
