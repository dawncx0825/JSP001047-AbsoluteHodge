module
public import Bridge.IsolateOrbit

/-! Replace a rationally generated dyadic row space by its integral
marked slice. Arithmetic orbit points need not themselves be integral. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Filter Topology OAI.NumberTheory.Transcendence.MumfordTate.Spec
variable {n : Type} {v : n → ℤ}

abbrev Space (n : Type) := Submodule ℚ_[2] (ℚ_[2] × (n → ℚ_[2]))

def dyadicRow (r : ℚ × (n → ℚ)) : ℚ_[2] × (n → ℚ_[2]) :=
  (r.1,fun i => r.2 i)

def rationallyGenerated (D : Space n) : Prop :=
  ∃ A : Set (ℚ × (n → ℚ)), Submodule.span ℚ_[2] (dyadicRow '' A) = D

def integralSlice (D : Space n) : Set (n → ℤ) := {w | markedRow w ∈ D}

variable [Fintype n]

/-- Rational descent of the linear span suffices. Clearing denominators
on the difference from the marked line preserves the first coordinate. -/
theorem slice_span {D : Space n} (hd : rationallyGenerated D)
    (hv : markedRow v ∈ D) : rowSpace (integralSlice D) = D := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact hw
  obtain ⟨A,ha⟩ := hd
  nth_rw 1 [← ha]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,u⟩,hu,rfl⟩
  have hr : dyadicRow (a,u) ∈ D := ha.le (Submodule.subset_span ⟨_,hu,rfl⟩)
  let b := fun i => u i - a * (v i : ℚ)
  obtain ⟨⟨d,hd⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) b
  change ∀ i, ∃ z : ℤ, (algebraMap ℤ ℚ) z = d • b i at h
  choose z hz using h
  have he (i) : (z i : ℚ_[2]) = d * ((u i : ℚ_[2]) - a * (v i : ℚ_[2])) := by
    have e : (z i : ℚ) = d * (u i - a * (v i : ℚ)) := by simpa [b] using hz i
    exact_mod_cast e
  let w := v + z
  have hw : markedRow w = markedRow v + (d : ℚ_[2]) •
      (dyadicRow (a,u) - (a : ℚ_[2]) • markedRow v) := by
    ext i
    · simp [markedRow,dyadicRow]
    · simp [markedRow,dyadicRow,w,he]
  have hw' : markedRow w ∈ D := by
    rw [hw]
    exact D.add_mem hv (D.smul_mem _ (D.sub_mem hr (D.smul_mem _ hv)))
  let W := rowSpace (integralSlice D)
  have hv' : markedRow v ∈ W := Submodule.subset_span ⟨v,hv,rfl⟩
  have ht : markedRow w ∈ W := Submodule.subset_span ⟨w,hw',rfl⟩
  rw [hw] at ht
  have hh := W.sub_mem ht hv'
  rw [add_sub_cancel_left] at hh
  have hd' : (d : ℚ_[2]) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd
  have hr' := W.add_mem ((W.smul_mem_iff hd').mp hh) (W.smul_mem (a : ℚ_[2]) hv')
  rwa [sub_add_cancel] at hr'

variable [DecidableEq n] {B : Pairing (Option n)} {G : Filtration (Option n)}

theorem eventually_dyadic_line (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (D : ℕ → Space n) (hv : ∀ k, markedRow v ∈ D k)
    (hd : ∀ k, rationallyGenerated (D k))
    (select : BadRanks B G v (integralSlice ∘ D)) :
    ∀ᶠ k in atTop, D k = ℚ_[2] ∙ markedRow v := by
  filter_upwards [eventually_equal hg h1 (integralSlice ∘ D) hv select] with k hk
  rw [← slice_span (hd k) (hv k)]
  unfold rowSpace
  congr 1
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact Set.mem_singleton_iff.mpr (congrArg markedRow (hk x hx))
  · rintro rfl
    exact ⟨v,hv k,rfl⟩


/-- One can apply this to the entire arithmetic orbit in a rationally
generated dyadic space. Only its normalization, not rationality of each
orbit point, is needed. -/
theorem eventually_dyadic_fixed (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (D : ℕ → Space n) (hv : ∀ k, markedRow v ∈ D k)
    (hd : ∀ k, rationallyGenerated (D k))
    (select : BadRanks B G v (integralSlice ∘ D)) :
    ∀ᶠ k in atTop, ∀ w ∈ D k, w.1 = 1 → w = markedRow v := by
  filter_upwards [eventually_dyadic_line hg h1 D hv hd select] with k hk
  intro w hw hw1
  rw [hk,Submodule.mem_span_singleton] at hw
  obtain ⟨c,rfl⟩ := hw
  have e : c = 1 := by simpa [markedRow] using hw1
  rw [e,one_smul]

end AbsoluteHodge.Isolate
