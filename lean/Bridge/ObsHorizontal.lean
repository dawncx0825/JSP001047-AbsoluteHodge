module
public import Bridge.ObsTransversal

/-! Local line variations supply continuous lifts of both filtrations,
and the multivariable horizontal flag criterion. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open Filter Topology Metric Module AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open OAI.NumberTheory.BirchSwinnertonDyer.BSD P6.PoGeo

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] {U : Set (σ → ℂ)}
    {B : Pairing ι} {F : (σ → ℂ) → Filtration ι}

def lines (B : Pairing ι) (F : (σ → ℂ) → Filtration ι) (U : Set (σ → ℂ)) : Prop :=
  ∀ (D : Set ℂ), IsOpen D → ∀ x v : σ → ℂ, (∀ t : D, x + t.val • v ∈ U) →
    P6.PoGeo.Varies (fun t : D => t.val) B.Q (fun t => F (x + t.val • v))

theorem lines_lifts (h : lines B F U) (ho : IsOpen U) (x : σ → ℂ) (hx : x ∈ U)
    (hp : PurePol B.Q (F x)) (j : ℤ) : liftsAt (fun y => F y j) x := by
  obtain ⟨R,hR,hs⟩ := Metric.isOpen_iff.mp ho x hx
  let c := R/4
  have hc : 0 < c := by unfold c; positivity
  let r : (σ → ℂ) → ℝ := fun y => ‖y - x‖/c
  have hr : Tendsto r (𝓝 x) (𝓝 0) := by
    have h : ContinuousAt r x := by unfold r; fun_prop
    simpa [r] using h.tendsto
  refine lifts_of_variations (F := F) hp hr ?_ j
  filter_upwards [hr.eventually (gt_mem_nhds zero_lt_one)] with y hr'
  let z := y - x
  let v := (r y : ℂ)⁻¹ • z
  have h0 : 0 ≤ r y := div_nonneg (norm_nonneg _) hc.le
  have h1 : r y ≤ 1 := le_of_lt hr'
  have hv : ‖v‖ ≤ c ∧ (r y : ℂ) • v = z := by
    by_cases hz : z = 0
    · simp [v,hz,hc.le]
    have hp : 0 < r y := div_pos (norm_pos_iff.mpr hz) hc
    refine ⟨?_,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') z⟩
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h0,
      inv_mul_le_iff₀ hp,show r y = ‖z‖ / c from rfl,div_mul_cancel₀ _ hc.ne']
  let b : diskThree → σ → ℂ := fun t => x + t.val • v
  
  have ht (t : diskThree) : b t ∈ U := by
    apply hs
    have tn := t.property
    rw [mem_ball,dist_zero_right] at tn
    rw [mem_ball,dist_eq_norm]
    change ‖x + _ - x‖ < R
    rw [add_sub_cancel_left,norm_smul]
    refine (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans_lt ?_
    exact (mul_lt_mul_of_pos_right tn hc).trans (by unfold c; linarith)
  refine ⟨h0,h1,b,?_,?_,h _ Metric.isOpen_ball x v ht⟩
  · simp [b,disk0]
  · change x + (r y : ℂ) • v = y
    rw [hv.2,show z = y - x from rfl,add_sub_cancel]

theorem lines_step (h : lines B F U) (ho : IsOpen U) (x : σ → ℂ) (hx : x ∈ U) :
    lineStep F x := by
  intro v j w hw
  let g := fun t : ℂ => x + t • v
  let D := g ⁻¹' U
  have hd : IsOpen D := ho.preimage (show Continuous g by unfold g; fun_prop)
  let z : D := ⟨0,by simpa [D,g] using hx⟩
  have he : F (x + z.val • v) = F x := by simp [z]
  obtain ⟨u,hu,ha,hm,hv⟩ := (h D hd x v (fun t => t.property)).extend z j w (he.symm ▸ hw)
  rw [he] at hv
  refine ⟨u,hu,ha,?_,hv⟩
  have heq : Filter.map Subtype.val (𝓝 z) = 𝓝 (0:ℂ) :=
    hd.isOpenEmbedding_subtypeVal.map_nhds_eq z
  rw [← heq,eventually_map]
  exact hm

theorem lines_horizontal (h : lines B F U) (ho : IsOpen U)
    (hp : ∀ x ∈ U, B.Pure (F x)) (x) (hx : x ∈ U) : MumfordTate.H.VHS.Horizontal F x := by
  have hu := ho.eventually_mem hx
  apply horizontal_of_lines (hu.mono fun y hy => hp y hy) _ (hu.mono fun y hy => lines_step h ho y hy)
  filter_upwards [hu] with y hy j
  apply lines_lifts h ho y hy _ j
  have m := (h {t : ℂ | True} isOpen_univ y 0 (fun t => by simpa using hy)).pure ⟨0,trivial⟩
  simpa using m

end AbsoluteHodge.Bridge.ObsGeom
