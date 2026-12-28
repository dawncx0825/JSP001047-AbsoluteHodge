module
public import Bridge.K1HaarTest
public import OAI.NumberTheory.Transcendence.Schanuel.Subharmonic.Limit

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds.HodgeBounds.AnnularComparison
open OAI.Analysis.Harmonic Schanuel Filter Topology Set Metric
variable {b : PairedAnnuli} {p : Circle → ℝ} {a : ℝ}

private lemma compact_cut {f : ℕ → Circle → ℝ} (hf : ∀ n, Continuous (f n))
    (ha : ∀ u, Antitone fun n => f n u) (hp : Continuous p)
    (h : ∀ u, ∃ n, f n u < p u) : ∃ n, ∀ u, f n u < p u := by
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover
    (fun n => {u | f n u < p u}) (fun n => isOpen_lt (hf n) hp)
    (fun u _ => mem_iUnion.mpr (h u))
    (fun n m => ⟨max n m,fun u hu => (ha u (le_max_left ..)).trans_lt hu,
      fun u hu => (ha u (le_max_right ..)).trans_lt hu⟩)
  exact ⟨n,fun u => hn (mem_univ u)⟩

def outside (b : PairedAnnuli) (u : Circle) := (b.high : ℂ) * u

lemma outside_mem (u : Circle) : outside b u ∈ b.shell := by
  rw [b.mem_shell]
  have eq : ‖outside b u‖ = b.high := by simp [outside,abs_of_pos b.high_pos]
  rw [eq]
  exact ⟨b.low_lt_high.le,le_rfl⟩

lemma smooth_test {g : ℂ → ℝ} (hg : SubharmonicLimit g b.shell) (hp : Continuous p)
    {ε : ℝ} (hi : ∀ u, g (b.phase u) < p u + ε) (ho : ∀ u, g (outside b u) < ε) :
    ∃ G, Subharmonic G b.shell ∧ g b.root ≤ G b.root ∧ (∀ u, G (b.phase u) ≤ p u + ε) ∧
      (∀ z : ℂ, ‖z‖ = b.high → G z ≤ ε) := by
  obtain ⟨f,hf,ha,hl⟩ := hg
  have co : Continuous (outside b) := continuous_const.mul continuous_subtype_val
  obtain ⟨n,hn⟩ := compact_cut (f:=fun n u => f n (b.phase u))
    (fun n => (hf n).continuousOn.comp_continuous b.continuous_phase b.phase_mem)
    (fun u => ha _ (b.phase_mem u)) (hp.add continuous_const)
    (fun u => ((hl _ (b.phase_mem u)).eventually (gt_mem_nhds (hi u))).exists)
  obtain ⟨m,hm⟩ := compact_cut (f:=fun n u => f n (outside b u))
    (fun n => (hf n).continuousOn.comp_continuous co outside_mem)
    (fun u => ha _ (outside_mem u)) (continuous_const (y:=ε))
    (fun u => ((hl _ (outside_mem u)).eventually (gt_mem_nhds (ho u))).exists)
  have hr := b.domain_subset_shell b.root_mem
  refine ⟨f (max n m),hf _,(ha _ hr).le_of_tendsto (hl _ hr) _,?_,?_⟩
  · exact fun u => (ha _ (b.phase_mem u) (le_max_left ..)).trans (hn u).le
  · intro z hz
    have eq : outside b (Circle.exp z.arg) = z := by
      rw [outside,← hz,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]
    rw [← eq]
    exact (ha _ (outside_mem _) (le_max_right ..)).trans (hm _).le

#print axioms smooth_test
end AbsoluteHodge.Bridge.K1
