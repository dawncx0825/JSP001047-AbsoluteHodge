module
public import Bridge.OrbitRealTubeTrack

/-! A chart at finite parameters gives a local model on any open
compactification, without extending the parameter continuously over
infinity. -/
@[expose] public noncomputable section
set_option maxHeartbeats 440000
namespace AbsoluteHodge.Bridge.Disk.Nearby
open OAI.NumberTheory.Transcendence Betti Set Topology

variable {Y W Z : Type} [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z]

theorem chart_track {a : Y → W} (ha : IsOpenEmbedding a)
    {u : Y → Z × ℂ} (hu : IsEmbedding u) (z₀ : Z)
    {E : Set W} {B : Set Z} {V : ℂ → Set Z} {T : Set ℂ}
    (op : IsOpen T) (ne : (1 : ℂ) ∉ T)
    (hit : ∀ y, (u y).1 ∈ V (u y).2)
    (onto : ∀ t ∈ T, ∀ z ∈ V t, ∃ y, u y = (z,t))
    (cut : ∀ y, (u y).2 ∈ T → (a y ∈ E ↔ (u y).1 ∈ B))
    (fixed : ∀ t ∈ T, B ⊆ V t) :
    ∃ (p : W → ℂ) (ρ : W → Z), Track p ρ E V B T := by
  classical
  let f : W → Z × ℂ := Function.extend a u (fun _ => (z₀,1))
  have e (y) : f (a y) = u y := ha.injective.extend_apply _ _ _
  let p : W → ℂ := fun w => (f w).2
  let ρ : W → Z := fun w => (f w).1
  have eq : p ⁻¹' T = a '' ((fun y => (u y).2) ⁻¹' T) := by
    ext x;constructor
    · intro (h : (f x).2 ∈ T)
      by_cases r : x ∈ range a
      · obtain ⟨y,rfl⟩ := r
        rw [e] at h
        exact ⟨_,h,rfl⟩
      · rw [show f x = (z₀,1) from Function.extend_apply' _ _ _ r] at h
        exact (ne h).elim
    · rintro ⟨y,hy,rfl⟩
      change (f (a y)).2 ∈ T
      rw [e];exact hy
  have sub : p ⁻¹' T ⊆ range a := eq.le.trans (image_subset_range _ _)
  refine ⟨p,ρ,⟨?_,?_,?_,?_,?_,fixed⟩⟩
  · rw [eq]
    exact ha.isOpenMap _ (op.preimage hu.continuous.snd)
  · let v : p ⁻¹' T → Y := ha.isEmbedding.toHomeomorph.symm ∘ Set.inclusion sub
    have hv : IsEmbedding v :=
      ha.isEmbedding.toHomeomorph.symm.isEmbedding.comp (.inclusion sub)
    have hw (x : p ⁻¹' T) : a (v x) = x.val :=
      congrArg Subtype.val (ha.isEmbedding.toHomeomorph.apply_symm_apply (Set.inclusion sub x))
    have eqv : (fun x : p ⁻¹' T => coords p ρ x.val) = u ∘ v := by
      funext x
      exact (congrArg f (hw x)).symm.trans (e (v x))
    rw [eqv]
    exact hu.comp hv
  · intro x hx
    obtain ⟨y,rfl⟩ := sub hx
    change (f (a y)).1 ∈ V (f (a y)).2
    rw [e];exact hit _
  · intro t ht z hz
    obtain ⟨y,ey⟩ := onto _ ht _ hz
    exact ⟨a y,congrArg Prod.fst ((e y).trans ey),congrArg Prod.snd ((e y).trans ey)⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := sub hx
    change (f (a y)).2 ∈ T at hx
    change _ ↔ (f (a y)).1 ∈ B
    rw [e] at hx ⊢
    exact cut _ hx

end AbsoluteHodge.Bridge.Disk.Nearby
