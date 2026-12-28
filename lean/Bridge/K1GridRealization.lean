module
public import Bridge.K1JoinVolume
public import Bridge.K1MeshTarget

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice Schanuel.CAT VolumeComparison
open Filter Topology
open scoped unitInterval Matrix.Norms.L2Operator
attribute [local instance] gate_primed present_slides
variable {F : ThermalInput} {X : Safe F.C.mood} {D : Console F X}
    {b : PairedAnnuli} (v : D.Valid b)



abbrev rootTime (b : PairedAnnuli) : I := ⟨b.h,b.h_pos.le,b.h_lt.le⟩

/-- The only interpolation parameters used are the two endpoints and the root.
One family of finite-index functions has to work for all moving boundary samples. -/
def GridRealization : Prop :=
  ∀ (r : Bool) (s : ℝ), 0 ≤ s → ∀ δ : ℝ, 0 < δ →
    ∃ᶠ p : ℕ in atTop, ∃ g : F.ι → ℂ → ℝ,
      (∀ᶠ i in F.b.U, Schanuel.SubharmonicLimit (g i) b.shell) ∧
      Tendsto (fun i => g i b.root) F.b.U
        (𝓝 (gridVolume v p δ r (fun _ => b.root) (fun _ => b.domain_subset_shell b.root_mem)
          (rootTime b) (b.h*s+(1-b.h)*b.slip D.A))) ∧
      (∀ θ : F.ι → Circle, Tendsto (fun i => g i (b.phase (θ i))) F.b.U
        (𝓝 (gridVolume v p δ r (fun i => b.phase (θ i)) (fun _ => b.phase_mem _) 1 s))) ∧
      (∀ θ : F.ι → Circle, Tendsto (fun i => g i (outside b (θ i))) F.b.U
        (𝓝 (gridVolume v p δ r (fun i => outside b (θ i)) (fun _ => outside_mem _) 0 (b.slip D.A))))

theorem tests_of_grid (realize : GridRealization v) : MeshTests v := by
  intro r s hs ε he
  obtain ⟨p,⟨g,sub,root,inner,outer⟩,close⟩ :=
    ((realize r s hs ((ε/4)/3) (by positivity)).and_eventually
      (join_close v (by positivity : 0 < ε/4))).exists
  refine ⟨g,sub.and ?_,?_,?_⟩
  · have lower := (abs_lt.mp (close r (fun _ => b.root) (fun _ => b.domain_subset_shell b.root_mem)
      (rootTime b) (b.h*s+(1-b.h)*b.slip D.A))).1
    apply (root.add_const ε).eventually (le_mem_nhds ?_)
    unfold Console.Valid.root
    unfold rootTime at lower
    linarith
  · intro θ
    have up := (abs_lt.mp (close r (fun i => b.phase (θ i)) (fun _ => b.phase_mem _) 1 s)).2
    simp only [Console.Valid.value,chord_one] at up
    have tend := (inner θ).sub (Slides.tendsto v r θ s)
    have cmp := tend.eventually (ge_mem_nhds (up.trans (by linarith : 2*(ε/4) < ε)))
    exact cmp.mono fun i hi => (sub_le_iff_le_add'.mp hi)
  · intro θ
    have up := (abs_lt.mp (close r (fun i => outside b (θ i)) (fun _ => outside_mem _) 0
      (b.slip D.A))).2
    rw [rim_zero,sub_zero] at up
    exact (outer θ).eventually (ge_mem_nhds (up.trans (by linarith)))
#print axioms tests_of_grid
end AbsoluteHodge.Bridge.K1
