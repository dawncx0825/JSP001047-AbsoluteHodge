module
public import Bridge.K1SmoothTest
public import Bridge.K1ShellCalls

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open Schanuel.Circuit Schanuel.Presentation Schanuel.ShiftedLattice MeasureTheory
open OAI.Analysis.Harmonic Filter Topology
open scoped OAI.Analysis.Harmonic
attribute [local instance] gate_primed present_slides
variable {F : ThermalInput} {X : Safe F.C.mood} {D : Console F X}
    {b : PairedAnnuli} (v : D.Valid b)


private lemma uniform_circle {ι : Type} {U : Ultrafilter ι} {q : ι → Circle → Prop}
    (h : ∀ θ : ι → Circle, ∀ᶠ i in U, q i (θ i)) :
    ∀ᶠ i in U, ∀ u, q i u := by
  have choose (i : ι) : ∃ u : Circle, q i u → ∀ w, q i w := by
    by_cases ok : ∀ w, q i w
    · exact ⟨1,fun _ => ok⟩
    push Not at ok
    obtain ⟨u,hu⟩ := ok
    exact ⟨u,fun hh => (hu hh).elim⟩
  choose θ hθ using choose
  exact (h θ).mono hθ

def PhaseLimit : Prop :=
  ∀ (θ : F.ι → Circle) (u : Circle), Tendsto θ F.b.U (𝓝 u) →
    ∀ r, v.phase θ r = v.phase (fun _ => u) r

/-- No uniform convergence on either rim is requested. -/
def MeshTests : Prop :=
  ∀ (r : Bool) (s : ℝ), 0 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ g : F.ι → ℂ → ℝ,
      (∀ᶠ i in F.b.U, Schanuel.SubharmonicLimit (g i) b.shell ∧
        call (v.root r) (v.root (!r)) (b.h * s + (1-b.h) * b.slip D.A) ≤ g i b.root + ε) ∧
      (∀ θ : F.ι → Circle, ∀ᶠ i in F.b.U,
        g i (b.phase (θ i)) ≤ D.bill r i (b.phase (θ i)) s + ε) ∧
      (∀ θ : F.ι → Circle, ∀ᶠ i in F.b.U, g i (outside b (θ i)) ≤ ε)

theorem mesh_calls (hc : ∀ r, Continuous (fun z => v.phase (fun _ => z) r))
    (hl : PhaseLimit v) (tests : MeshTests v) : ShellCalls v := by
  intro r s hs ε he
  have hp : Continuous (innerCall v r s) := by unfold innerCall; fun_prop
  obtain ⟨g,hr,hi,ho⟩ := tests r s hs (ε/3) (by positivity)
  have inner : ∀ᶠ i in F.b.U, ∀ u, g i (b.phase u) < innerCall v r s u + ε := by
    apply uniform_circle
    intro θ
    obtain ⟨u,_,hu⟩ := isCompact_univ.ultrafilter_le_nhds' (F.b.U.map θ) (Eventually.of_forall
      (fun i => Set.mem_univ i))
    have tθ : Tendsto θ F.b.U (𝓝 u) := hu
    have pay := Slides.tendsto v r θ s
    rw [hl θ u tθ r,hl θ u tθ (!r)] at pay
    have sub := pay.sub (hp.continuousAt.tendsto.comp tθ)
    change Tendsto _ _ (𝓝 (innerCall v r s u - innerCall v r s u)) at sub
    rw [sub_self] at sub
    filter_upwards [hi θ,sub.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with i h1 h2
    change D.bill r i (b.phase (θ i)) s - innerCall v r s (θ i) < ε/3 at h2
    linarith
  obtain ⟨i,⟨⟨hsub,hroot⟩,hin⟩,hout⟩ := ((hr.and inner).and (uniform_circle (q:=fun i u => g i (outside b u) ≤ ε/3) ho)).exists
  obtain ⟨G,hG,above,low,high⟩ := smooth_test hsub hp hin (fun u => (hout u).trans_lt (by linarith))
  exact ⟨G,hG,hroot.trans (add_le_add above (by linarith)),low,high⟩

#print axioms mesh_calls
end AbsoluteHodge.Bridge.K1
