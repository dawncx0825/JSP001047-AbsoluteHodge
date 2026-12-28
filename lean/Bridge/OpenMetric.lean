module
public import Bridge.OpenPrincipal
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-! Square local equations and add them with nonnegative smooth weights.
At each point one weight is one, so the local quotient is strictly
positive even on the divisor. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Cartier
open Filter Set Topology
open OAI.NumberTheory.Transcendence Analytic
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
variable {Y : Type} [TopologicalSpace Y] [Plots Y] {B : Set Y}
    (E : Equations B) (b : Y → Y → ℝ)
    (sb : ∀ i y, SmoothAt (b i) y) (nb : ∀ i y, 0 ≤ b i y)
    (sub : ∀ i, tsupport (b i) ⊆ interior (E.U i))

def radius (J : Finset Y) (y : Y) : ℝ := ∑ i ∈ J, b i y * ‖E.f i y‖^2

theorem norm_sq_smooth {f : Y → ℂ} {y : Y} (hf : HolAt f y) :
    SmoothAt (fun z => ((‖f z‖^2:ℝ):ℂ)) y := by
  simp only [Complex.sq_norm,← Complex.mul_conj]
  exact hf.smoothAt.mul hf.smoothAt.conj

include sub in
theorem local_div (i x : Y) (hi : x ∈ interior (E.U i)) (j : Y) :
    ∃ u : Y → ℂ, HolAt u x ∧ (j = i → u x = 1) ∧
      ∀ᶠ y in 𝓝 x, b j y * ‖E.f j y‖^2 = ‖E.f i y‖^2 * (b j y * ‖u y‖^2) := by
  by_cases e : j = i
  · subst j
    exact ⟨fun _ => 1,regAt_const,fun _ => rfl,Eventually.of_forall fun y => by simp [mul_comm]⟩
  by_cases h : x ∈ tsupport (b j)
  · obtain ⟨u,hu,eq⟩ := E.div i j x (interior_subset hi) (interior_subset (sub j h))
    refine ⟨u,hu,fun h => (e h).elim,?_⟩
    filter_upwards [eq] with y hy
    rw [hy,norm_mul,mul_pow]
    ring
  · refine ⟨fun _ => 0,regAt_const,fun h => (e h).elim,?_⟩
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    change b j y = 0 at hy
    rw [hy,zero_mul,zero_mul,mul_zero]

include sb nb sub in
theorem local_radius (J : Finset Y) (x i : Y) (hi : i ∈ J) (one : b i x = 1) :
    ∃ g : Y → ℝ, ∀ᶠ y in 𝓝 x, HolAt (E.f i) y ∧
      SmoothAt (fun z => (g z : ℂ)) y ∧ 0 < g y ∧
      radius E b J y = ‖E.f i y‖^2 * g y ∧ (E.f i y = 0 ↔ y ∈ B) := by
  have h : x ∈ interior (E.U i) := sub i (subset_closure (show b i x ≠ 0 by rw [one]; exact one_ne_zero))
  choose u hu h1 eq using local_div E b sub i x h
  let g := fun y => ∑ j ∈ J, b j y * ‖u j y‖^2
  have pos : 0 < g x := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (nb j _) (sq_nonneg _)) ⟨i,hi,?_⟩
    simp [one,h1 i rfl]
  have sm : SmoothAt (fun z => (g z : ℂ)) x := by
    simp only [g,Complex.ofReal_sum,Complex.ofReal_mul]
    exact RegAt.sum (fun j _ => (sb j x).ofReal.mul (norm_sq_smooth (hu j)))
  have cg : ContinuousAt g x := sm.re.continuousAt
  have allEq : ∀ᶠ y in 𝓝 x, ∀ j ∈ J, b j y * ‖E.f j y‖^2 =
      ‖E.f i y‖^2 * (b j y * ‖u j y‖^2) := (eventually_all_finset _).mpr fun j _ => eq j
  refine ⟨g,?_⟩
  filter_upwards [isOpen_interior.eventually_mem h,sm.eventually,
    cg.eventually (Ioi_mem_nhds pos),allEq] with y hy sy py ey
  refine ⟨E.hol i y (interior_subset hy),sy,py,?_,E.zero i y (interior_subset hy)⟩
  unfold radius g
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl ey

theorem metric [CompactSpace Y] [HasBump Y] (E : Equations B) :
    ∃ r : Y → ℝ, (∀ x, SmoothAt (fun y => (r y : ℂ)) x) ∧ (∀ x, 0 ≤ r x) ∧
      (∀ x, r x = 0 ↔ x ∈ B) ∧
      ∀ x, ∃ (f : Y → ℂ) (g : Y → ℝ), ∀ᶠ y in 𝓝 x, HolAt f y ∧
        SmoothAt (fun z => (g z : ℂ)) y ∧ 0 < g y ∧ r y = ‖f y‖^2 * g y := by
  classical
  choose b sb sub _ nb one using fun x => exists_bump (interior_mem_nhds.mpr (E.near x))
  let U := fun x => interior {y | b x y = 1}
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (one x)⟩)
  have atx (x : Y) : ∃ (f : Y → ℂ) (g : Y → ℝ), ∀ᶠ y in 𝓝 x, HolAt f y ∧
      SmoothAt (fun z => (g z : ℂ)) y ∧ 0 < g y ∧
      radius E b J y = ‖f y‖^2 * g y ∧ (f y = 0 ↔ y ∈ B) := by
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
    exact ⟨E.f i,local_radius E b sb (fun i y => (nb i y).1) sub J x i hi
      (show x ∈ {y | b i y = 1} from interior_subset hu)⟩
  refine ⟨radius E b J,?_,fun x => Finset.sum_nonneg (fun i _ =>
    mul_nonneg (nb i x).1 (sq_nonneg _)),?_,?_⟩
  · intro x
    obtain ⟨f,g,h⟩ := atx x
    obtain ⟨hf,hg,_⟩ := h.self_of_nhds
    refine ((norm_sq_smooth hf).mul hg).congr ?_
    filter_upwards [h] with y hy
    rw [hy.2.2.2.1,Complex.ofReal_mul]
  · intro x
    obtain ⟨f,g,h⟩ := atx x
    obtain ⟨_,_,p,e,z⟩ := h.self_of_nhds
    rw [e,mul_eq_zero,or_iff_left p.ne',sq_eq_zero_iff,norm_eq_zero,z]
  · intro x
    obtain ⟨f,g,h⟩ := atx x
    exact ⟨f,g,h.mono fun _ a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩⟩

#print axioms metric
end AbsoluteHodge.Bridge.Disk.Shore.Cartier
