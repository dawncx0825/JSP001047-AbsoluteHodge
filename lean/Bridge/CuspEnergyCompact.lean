module
public import Bridge.CuspEnergyContraction
public import OAI.NumberTheory.Transcendence.Geo.Kahler.LocalDirac
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Oriented

/-! Compact ambient forms have bounded pointwise density relative to
volume. At a full-tensor zero the constant can be made arbitrarily
small uniformly on a neighborhood. Only one source chart is needed
at each point, allowing the target charts to vary freely. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open OAI.NumberTheory.Transcendence Analytic Kahler Form Module Filter Topology Set
open scoped ComplexOrder
set_option maxHeartbeats 2200000
variable {X : Type} [TopologicalSpace X] [Plots X] (τ : KForm X) (α : Form X)
    {n : ℕ} (e : Chart X (Cn n)) (b : Basis (Fin (finrank ℝ (Cn n))) ℝ (Cn n))

def localDensity (y : Cn n) :=
  density (τ.form.eval e.symm y) b (α.eval e.symm y) (α.eval e.symm y)

def BoundedAt (C : ℝ) (x : X) : Prop :=
  ∃ (n : ℕ) (e : Chart X (Cn n)) (b : Basis (Fin (finrank ℝ (Cn n))) ℝ (Cn n)),
    Paired b ∧ x ∈ e.source ∧
    localDensity τ α e b (e x) ≤ (C : ℂ) * localDensity τ 1 e b (e x)

theorem localDensity_continuous :
    ContinuousOn (localDensity τ α e b) e.target :=
  (density_smooth (smooth_chart e τ.form) (fun _ => τ.positive e)
    b (smooth_chart e α) (smooth_chart e α)).continuousOn

theorem localDensity_nonneg (hb : Paired b) {y} (hy : y ∈ e.target) :
    0 ≤ localDensity τ α e b y := density_nonneg (τ.positive e hy) hb _

theorem volumeDensity_pos (hb : Paired b) {y} (hy : y ∈ e.target) :
    0 < localDensity τ 1 e b y := by
  rw [localDensity,eval_one (tests_chart e hy)]
  exact τ.density_pos e hy _ hb one_ne_zero

theorem boundedAt_near {x : X} (hb : Paired b) (hx : x ∈ e.source)
    {C : ℝ} (h : (localDensity τ α e b (e x)).re < C * (localDensity τ 1 e b (e x)).re) :
    ∀ᶠ y in 𝓝 x, BoundedAt τ α C y := by
  have cont (f : Form X) :
      ContinuousAt (fun y => (localDensity τ f e b (e y)).re) x :=
    Complex.continuous_re.continuousAt.comp
      (((localDensity_continuous τ f e b).continuousAt (e.open_target.mem_nhds
        (e.map_source hx))).comp (e.continuousAt hx))
  filter_upwards [e.open_source.eventually_mem hx,
    (cont α).eventually_lt (continuousAt_const.mul (cont 1)) h] with y hy e'
  refine ⟨n,e,b,hb,hy,?_,?_⟩
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact e'.le
  · have hα := (localDensity_nonneg τ α e b hb (e.map_source hy)).2
    have h₁ := (localDensity_nonneg τ 1 e b hb (e.map_source hy)).2
    simp only [Complex.zero_im] at hα h₁
    rw [← hα,Complex.mul_im,← h₁,Complex.ofReal_im,mul_zero,zero_mul,zero_add]

variable [CManifold X]

theorem boundedAt_zero {x : X} (h : α.ZeroAt x) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ y in 𝓝 x, BoundedAt τ α C y := by
  obtain ⟨n,e,hx⟩ := CManifold.exists_dim x
  obtain ⟨b,hb⟩ := exists_paired (Cn n)
  apply boundedAt_near τ α e b hb hx
  have e0 : localDensity τ α e b (e x) = 0 := by
    rw [localDensity,(zeroAt_chart e hx).mp h,map_zero]
  rw [e0,Complex.zero_re]
  exact mul_pos hc (volumeDensity_pos τ e b hb (e.map_source hx)).1

theorem boundedAt_uniform [CompactSpace X] : ∃ C : ℝ, 0 < C ∧ ∀ x, BoundedAt τ α C x := by
  let V : ℕ → Set X := fun n => interior {x | BoundedAt τ α (n+1 : ℝ) x}
  have mv : Monotone V := by
    intro i j h
    apply interior_mono
    rintro x ⟨n,e,b,hb,hx,he⟩
    refine ⟨n,e,b,hb,hx,he.trans (mul_le_mul_of_nonneg_right ?_
      (localDensity_nonneg τ 1 e b hb (e.map_source hx)))⟩
    exact_mod_cast Nat.succ_le_succ h
  have cover : (univ : Set X) ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n,e,hx⟩ := CManifold.exists_dim x
    obtain ⟨b,hb⟩ := exists_paired (Cn n)
    obtain ⟨i,hi⟩ := exists_nat_gt ((localDensity τ α e b (e x)).re /
      (localDensity τ 1 e b (e x)).re)
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (boundedAt_near τ α e b hb hx
      ((div_lt_iff₀ (volumeDensity_pos τ e b hb (e.map_source hx)).1).mp
        (hi.trans (lt_add_one _))))⟩
  obtain ⟨i,h⟩ := isCompact_univ.elim_directed_cover V (fun _ => isOpen_interior)
    cover mv.directed_le
  exact ⟨i+1,by positivity,fun x => (show V i ⊆ {x | BoundedAt τ α (i+1 : ℝ) x} from interior_subset) (h (mem_univ x))⟩

#print axioms boundedAt_zero
#print axioms boundedAt_uniform
end AbsoluteHodge.Bridge.Disk.Shore
