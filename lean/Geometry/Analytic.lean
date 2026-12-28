module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Local slices of a complex zero set -/

@[expose] public section
namespace AbsoluteHodge.Analytic
open Filter Topology Function Set
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def Cut (S : Set E) : Prop :=
  ∀ x ∈ S, ∃ (ι : Type), Finite ι ∧ ∃ f : ι → E → ℂ,
    (∀ i, AnalyticAt ℂ (f i) x) ∧ ∀ᶠ z in 𝓝 x, (z ∈ S ↔ ∀ i, f i z = 0)

def Arc (S : Set E) : Prop :=
  ∃ g : ℂ → E, AnalyticAt ℂ g 0 ∧ (∀ᶠ t in 𝓝 0, g t ∈ S) ∧
    ¬ (∀ᶠ t in 𝓝 0, g t = g 0)

def Iso (S : Set E) (x : E) : Prop := ∀ᶠ y in 𝓝 x, y ∈ S → y = x

def NoRegular (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ g : E → ℂ, AnalyticAt ℂ g x →
    (∀ᶠ y in 𝓝 x, y ∈ S → g y = 0) → fderiv ℂ g x = 0

variable {S : Set E}

theorem flat_zero (h : NoRegular S) {x : E} (hx : x ∈ S) {f : E → ℂ}
    (hf : AnalyticAt ℂ f x) (hz : ∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 := by
  obtain ⟨U,hU,hxU,hu⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and hz)
  have ha : AnalyticOnNhd ℂ f U := fun y hy => (hU hy).1
  have van (n : ℕ) (y : E) (hy : y ∈ U) (hs : y ∈ S) (m : Fin n → E) :
      iteratedFDeriv ℂ n f y m = 0 := by
    induction n generalizing y with
    | zero => rw [iteratedFDeriv_zero_apply]; exact (hU hy).2 hs
    | succ n ih =>
      let l := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (Fin.tail m)
      have han := ha.iteratedFDeriv n y hy
      have hd := h y hs (l ∘ iteratedFDeriv ℂ n f) ((l.analyticAt _).comp han) (by
        filter_upwards [hxU.mem_nhds hy] with z hzu hzs
        exact ih z hzu hzs _)
      rw [(l.hasFDerivAt.comp y han.differentiableAt.hasFDerivAt).fderiv] at hd
      rw [iteratedFDeriv_succ_apply_left]
      exact DFunLike.congr_fun hd (m 0)
  obtain ⟨p,r,hp⟩ := hf
  have he : ∀ᶠ y in 𝓝 x, y - x ∈ Metric.eball (0 : E) r :=
    (show ContinuousAt (fun y => y - x) x from continuousAt_id.sub continuousAt_const)
      (by simpa using Metric.eball_mem_nhds (0 : E) hp.r_pos)
  filter_upwards [he] with y hy
  have hsum := hp.hasSum_iteratedFDeriv hy
  simp only [van _ x hu hx, smul_zero, add_sub_cancel] at hsum
  exact hsum.unique hasSum_zero

theorem NoRegular.open_set (h : NoRegular S) (hs : Cut S) : IsOpen S := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨ι,hi,f,hf,he⟩ := hs x hx
  have hv : ∀ᶠ y in 𝓝 x, ∀ i, f i y = 0 := eventually_all.mpr fun i =>
    flat_zero h hx (hf i) (he.mono fun _ e hs => e.mp hs i)
  exact (he.and hv).mono fun _ h => h.1.mpr h.2

end AbsoluteHodge.Analytic
