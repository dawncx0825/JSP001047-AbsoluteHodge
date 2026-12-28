module
public import Bridge.GridPost

/-! Uniform control for a fixed choice of packets. The stage and the diagram
format are fixed first. For a finite family of charts this gives a single
large set of indices for every diagram, complex position and angle. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Post
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.MovingFlags HodgeBounds.DiagramBounds Seating Arena SeedCompilation PP LimitStates
attribute [local instance] Arena.Facts.holds FullBand.Core.holds StateSpace.CoreLaw.holds

variable [Digit] {I : Type} {V : Chapel} {a : ℕ → Hour V I} {u : Ultrafilter ℕ}
    {k : LogScale u} {x : EvaluationWindow a} {s : SeedCompilation.Stage} {t : Therm}

theorem profile_clear (prof : Profiled k t x) (big : ∀ i, 2 ≤ k.height i)
    (ht : s.T = t.width) (f : HodgeBounds.Format) :
    ∀ᶠ i in u, ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ z θ, Clear s (k.height i) d.plate.src (x.sings t k.height f.C i z θ) := by
  let L := 2 * t.width * (f.N : ℝ)
  have hw := t.width_nonneg
  have hL : 0 ≤ L := by unfold L; positivity
  let ε := s.δ^2 / (L+1)
  have hs := s.δ_pos
  have he : 0 < ε := by unfold ε; positivity
  have small : L * ε ≤ s.δ^2 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans ?_
    exact (le_div_iff₀' (by linarith : 0 < L+1)).mp (le_refl _)
  have grows := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp k.grows)
  filter_upwards [prof.still big he,grows.eventually (eventually_ge_atTop s.s)] with i still large
  intro d fits z θ
  have pos := (Real.log_nonneg (one_le_two.trans (big i)))
  have all := still f.C z θ
  refine ⟨large,?_,?_⟩
  · rw [ht]
    exact fun b r g => (all b r g).caps
  · rw [ht]
    have bound := (all.source hw (mul_nonneg he.le pos) d.plate.src).displacement_id hw
    rw [sub_zero] at bound
    apply le_of_sq_le_sq _ (mul_nonneg hs.le (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt pos]
    refine bound.trans ?_
    calc
      _ ≤ 2 * t.width * ((f.N : ℝ) * (ε * Real.log (k.height i))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fits.src.card) (mul_nonneg he.le pos))
          (by positivity)
      _ = L * ε * Real.log (k.height i) := by unfold L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small pos

variable [Finite I] {S : Scale ℕ} {k' : LogScale S.U} {R : ℕ} {U : Ultrafilter ℕ}

def chart_scope (tr : S.Trace k') (E : ArchCharts V) (plays : ∀ j, (E j).Plays R)
    (G : Choices a U → ∀ j, ChartGrid a k' R j) (hi : ℝ)
    (ht : s.T = Therm.front.width) (f : HodgeBounds.Format) : Scope S.U (Choices a U) where
  good i m := ∀ j, ∀ d : Desc a i, d.Fits f (k'.height i) →
    ∀ z θ, Clear s (k'.height i) d.plate.src
      ((ChartGrid.devices E G hi m j).view.sings Therm.front k'.height f.C i z θ)
  often m := eventually_all.mpr fun j =>
    profile_clear ((G m j).profile (hi := hi) E tr plays) tr.large ht f

def Scope.both {ι : Type} {U : Ultrafilter ι} {M : Type*}
    (q r : Scope U M) : Scope U M where
  good i m := q.good i m ∧ r.good i m
  often m := (q.often m).and (r.often m)

end AbsoluteHodge.Bridge.K1.Post
