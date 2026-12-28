module
public import Bridge.K1Wave
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DiskClipping

/-! Transfer a uniformly clipped Cast on the unit disk to the actual
specializing disk. The clip radius is independent of the embedding,
the particular disk, and the number of replicas. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.CAT Schanuel.Circuit Schanuel.ShiftedLattice
open Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating Arena
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {Y : Type} [Alphabet Y] [AddCommGroup Y]
    {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {I : F.SynchronizedShift F.A}
    {T J S L ε : ℝ} {y : ℂ → F.A Y}

set_option maxHeartbeats 1000000 in
theorem shade_of_limit (hk : 1 < F.k) (h : Visor.Limit I (T+J) ε L Y) (hj : 0 ≤ J)
    (hy : DiskAt T S y) : Shade I J S L ε y := by
  let R := Real.exp (-4*S/5)
  have rp : 0 < R := Real.exp_pos _
  have rn : (R : ℂ) ≠ 0 := by exact_mod_cast rp.ne'
  let D := Metric.closedBall (0 : ℂ) 1
  let up (z : ℂ) := z * (R : ℂ)
  let down (z : ℂ) := z / (R : ℂ)
  have inside : Set.MapsTo up D (specDom S) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    change dist (z * (R:ℂ)) 0 ≤ R
    rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le]
    exact mul_le_of_le_one_left rp.le hz
  have outside : Set.MapsTo down (specDom S) D := by
    intro z hz
    change dist z 0 ≤ R at hz
    change dist (z / (R : ℂ)) 0 ≤ 1
    rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le,
      div_le_iff₀ rp,one_mul]
    rwa [dist_zero_right] at hz
  have holo : WHolo (fun z => F.A.shift (y (up z)) J) D :=
    (hy.holo.map (F.A.wMap_shift J)).comp (by unfold up;fun_prop)
      (by unfold up;fun_prop) inside
  let v : C(Circle, F.A Y) := ⟨fun z => F.A.shift (y (up z)) J,
    holo.continuousOn.comp_continuous continuous_subtype_val
      (fun z => Metric.sphere_subset_closedBall z.property)⟩
  have atv (z : Circle) : Caps 0 (T+J) (v z) :=
    thaw_input hj (hy.caps _ (inside (Metric.sphere_subset_closedBall z.property)))
  filter_upwards [(h.record v atv).2] with c hc
  obtain ⟨w,pad,near⟩ := hc
  refine ⟨fill w ∘ down, (wholo_fill w).comp (by unfold down;fun_prop)
    (by unfold down;fun_prop) outside, ⟨_,fun _ hz => pad _ (outside hz)⟩, ?_⟩
  intro z hz
  have eq := holo.eq_fill v (fun _ => rfl) (outside hz)
  have iden : up (down z) = z := div_mul_cancel₀ z rn
  simp only [iden] at eq
  have le := near _ (outside hz)
  rw [← eq,dist_comm] at le
  exact (div_le_iff₀ (uMac_pos hk c.n)).mpr le


variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {v : Invoice ι N}

def Protects (_v : Invoice ι N) (T J ε L : ℝ) : Prop :=
  ∀ {k : ℝ} {R : B → ℕ → Type} {X : Type} [Alphabet X] [AddCommGroup X]
    {m : SampleProduct ι R X} {p : Plan R N}, Ready k m p →
    ∀ (c : GateScale k) [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
      (r : c.fuel.SynchronizedShift c.fuel.A)
      {S : ℝ} {z : ℂ → c.fuel.A X},
      DiskAt T S z → Shade r J S L ε z

theorem protects (clip : Visor.Uniform) (sign : v.Signed)
    (ht : 0 ≤ T) (hj : 0 ≤ J) (he : 0 < ε) :
    ∃ L ≥ (1 : ℝ), Protects v T J ε L := by
  obtain ⟨L,hL,cast⟩ :=
    clip (max 0 v.budget) (T+J) ε (le_max_left ..) (add_nonneg ht hj) he
  refine ⟨L,hL,?_⟩
  intro k R X _ _ m p ready c _ _ r S z hz
  have hw := (sign k m p ready).2
  rw [width_prod] at hw
  have bound : width X ≤ max 0 v.budget * Real.log c.fuel.k :=
    (le_add_of_nonneg_right (width_nonneg _)).trans (hw.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg ready.one)))
  have hk : 1 < c.fuel.k := one_lt_two.trans_le c.large
  exact shade_of_limit hk (cast hk r X bound) hj hz

end AbsoluteHodge.Bridge.K1
