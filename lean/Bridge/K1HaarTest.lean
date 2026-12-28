module
public import Bridge.K1DeckAverage
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.PairedAnnuli

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
open OAI.Analysis.Harmonic InnerProductSpace Set Metric Real Filter
open scoped Topology
variable {δ : ℝ} {z w : ℂ}

open MeasureTheory
open scoped OAI.Analysis.Harmonic
variable (b : PairedAnnuli)

theorem deck_descend (p : Circle → ℝ) (hc : Continuous p)
    (hs : ∀ u v : Circle, u ^ b.e.val = v ^ b.e.val → p u = p v) :
    ∃ f : ℂ → ℝ, ContinuousOn f (sphere 0 1) ∧ ∀ u, f (mirror b (b.phase u)) = p u := by
  classical
  choose s sectionEq using deck_onto b
  have cm : Continuous (deckAngle b) := by unfold deckAngle; fun_prop
  have hq := cm.isClosedMap.isQuotientMap cm (deck_onto b)
  have eq : (p ∘ s) ∘ deckAngle b = p := by
    funext x
    exact hs _ _ (inv_injective (sectionEq (deckAngle b x)))
  have h : Continuous (p ∘ s) := hq.continuous_iff.mpr (eq.symm ▸ hc)
  let f (z : ℂ) := if hz : z ∈ sphere (0 : ℂ) 1 then p (s ⟨z,hz⟩) else 0
  have fe (u : Circle) : f ↑u = p (s u) := by simp [f]; rfl
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · exact h.congr (fun u => (fe u).symm)
  · intro u
    rw [mirror_phase,fe]
    exact congrFun eq u

def ShellTest (p : Circle → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : ℂ → ℝ, Subharmonic g b.shell ∧ a ≤ g b.root + ε ∧
    (∀ u, g (b.phase u) ≤ p u + ε) ∧ (∀ z : ℂ, ‖z‖ = b.high → g z ≤ ε)

theorem haar_test {p : Circle → ℝ} {a : ℝ} (hc : Continuous p) (hn : ∀ u, 0 ≤ p u)
    (hd : ∀ u v : Circle, u ^ b.e.val = v ^ b.e.val → p u = p v)
    (hs : exp (-b.S) / b.c ≤ 1/2) (t : ShellTest b p a) :
    a ≤ (b.h + 8 * (exp (-b.S) / b.c)) * ∫ u, p u ∂circleMeasure := by
  obtain ⟨f,hf,e⟩ := deck_descend b p hc hd
  have pos (z) (hz : z ∈ sphere (0 : ℂ) 1) : 0 ≤ f z := by
    obtain ⟨u,hu⟩ := deck_onto b ⟨z,hz⟩
    have eq : mirror b (b.phase u) = z := by rw [mirror_phase,hu]
    rw [← eq,e]
    exact hn u
  by_contra! ht
  let y := (b.h + 8 * (exp (-b.S) / b.c)) * ∫ u, p u ∂circleMeasure
  have hy : y < a := ht
  obtain ⟨g,hg,hr,hi,ho⟩ := t ((a-y)/3) (by linarith)
  have cmp := shell_mean b hg hf pos (fun z hz => by
    have eu := b.phase_arg hz
    rw [← eu,e]
    apply hi) ho hs
  rw [deck_average b hf] at cmp
  simp_rw [e] at cmp
  change g b.root ≤ y + _ at cmp
  linarith
#print axioms haar_test
end AbsoluteHodge.Bridge.K1
