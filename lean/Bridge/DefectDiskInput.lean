module
public import Bridge.DefectSchwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.LocallyConstant.Basic

/-! Uniform continuity at the center along a family of disks.
All signs are fixed at the center and propagated separately on each disk. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer.BSD VHS P6.PoGeo
open Set Filter Topology Matrix Metric
open scoped Matrix.Norms.Operator ComplexConjugate

abbrev diskThree := ball (0:ℂ) 3

def disk0 : diskThree := ⟨0,mem_ball_self (by norm_num)⟩

def diskAt (s : ℝ) (h : 0 ≤ s) (h' : s ≤ 1) : diskThree :=
  ⟨s,by rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]; linarith⟩

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace A]
local notation "M" => Matrix ι ι ℂ
variable {w : ι → ℤ} {B : Matrix ι ι ℂ} {F : A → Fil ι} {z : A}

theorem signed_disk {H : diskThree → Fil ι}
    (h : Varies (fun x : diskThree => x.val) B H)
    (hs : ∃ g, PurePol.Signed B (H disk0) w g) :
    ∃ f : ℂ → Fil ι, (∀ t : diskThree, f t = H t) ∧ ∀ u ∈ diskThree, GoodAt w B f u := by
  have : ContractibleSpace diskThree :=
    (convex_ball (0:ℂ) 3).contractibleSpace ⟨0,disk0.property⟩
  have signed : ∀ t : diskThree, ∃ g, PurePol.Signed B (H t) w g := by
    have lc : IsLocallyConstant (fun x => ∃ g, PurePol.Signed B (H x) w g) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      obtain ⟨_,_,hg⟩ := (h.pure x).signed
      obtain ⟨_,_,he,_⟩ := h.matrix hg
      filter_upwards [he] with y hy
      exact propext ((h.pure x).signed_iff_of (h.pure y) hg hy.1 hy.2 w).symm
    exact fun t => (lc.apply_eq_of_preconnectedSpace disk0 t).mp hs
  classical
  let f : ℂ → Fil ι := fun t => if ht : t ∈ diskThree then H ⟨t,ht⟩ else H disk0
  have eq (t : diskThree) : f t = H t := dite_eq_left t.property
  refine ⟨f,eq,?_⟩
  intro u hu
  let t : diskThree := ⟨u,hu⟩
  obtain ⟨g,hg⟩ := signed t
  obtain ⟨a,ha,ea,da⟩ := h.matrix hg
  have cf : ∀ᶠ v in 𝓝 u, Frames w (f v) (a v) := by
    change ∀ᶠ v in 𝓝 t.val, _
    rw [← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq t,eventually_map]
    filter_upwards [ea] with v hv
    rw [eq]
    obtain ⟨_,hh⟩ := signed v
    exact ((h.pure v).frames hh).change hv.1 hv.2
  have aa : AnalyticAt ℂ a u := analytic_col_iff.mpr ha
  refine ⟨?_,⟨a,aa,cf⟩,(horizAt_iff_columns aa cf).mpr ?_⟩
  · change Polar w B (f t.val)
    rw [eq]
    exact ((h.pure t).opposed hg).polar
  · intro i
    change deriv _ t.val ∈ f t.val _
    rw [eq]
    exact da i

theorem lifts_of_variations (hz : PurePol B (F z))
    {r : A → ℝ} (hr : Tendsto r (𝓝 z) (𝓝 0))
    (h : ∀ᶠ t in 𝓝 z, ∃ (h0 : 0 ≤ r t) (h1 : r t ≤ 1) (a : diskThree → A),
      a disk0 = z ∧ a (diskAt _ h0 h1) = t ∧ Varies (fun x : diskThree => x.val) B (F ∘ a))
    (j : ℤ) : liftsAt (fun t => F t j) z := by
  obtain ⟨w,g,hg⟩ := hz.signed
  apply lifts_of_disks (hz.opposed hg).polar hr _ j
  filter_upwards [h] with t ht
  obtain ⟨h0,h1,a,e0,e1,hd⟩ := ht
  obtain ⟨f,ef,hf⟩ := signed_disk (w := w) hd ⟨g,by simpa [e0] using hg⟩
  exact ⟨h0,h1,f,(ef disk0).trans (congrArg F e0),
    (ef (diskAt _ h0 h1)).trans (congrArg F e1),hf⟩

end AbsoluteHodge.Bridge.Disk
