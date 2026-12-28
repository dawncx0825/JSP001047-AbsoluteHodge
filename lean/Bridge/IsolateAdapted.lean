module
public import Geometry.FixedPart

/-! A single linear section adapted to all the steps of an image filtration.
It produces a fixed smaller filtration for the residue computation in
Zhang–Yang, Lemma 3.2. No assumption on the position of the kernel. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Module Submodule
variable {V Q : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]

private theorem lift_step (π : V →ₗ[ℂ] Q) (G : Submodule ℂ V) :
    ∃ L : Q →ₗ[ℂ] V, ∀ x ∈ G.map π, L x ∈ G ∧ π (L x) = x := by
  let D := G.map π
  let f : G →ₗ[ℂ] D := π.restrict (fun x hx => ⟨x,hx,rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨x,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective f
    (LinearMap.range_eq_top.mpr hf)
  obtain ⟨W,h⟩ := D.exists_isCompl
  refine ⟨G.subtype.comp (s.comp (D.projectionOnto W h)),fun x hx => ?_⟩
  have hx' : D.projectionOnto W h x = ⟨x,hx⟩ := projectionOnto_apply_left h ⟨x,hx⟩
  simp only [LinearMap.comp_apply,hx']
  exact ⟨(s ⟨x,hx⟩).property,congrArg Subtype.val (LinearMap.congr_fun hs ⟨x,hx⟩)⟩

private theorem lift_range (π : V →ₗ[ℂ] Q) (G : ℤ → Submodule ℂ V) (hg : Antitone G)
    (b : ℤ) (k : ℕ) :
    ∃ L : Q →ₗ[ℂ] V, ∀ j : ℤ, b - k ≤ j → j ≤ b →
      ∀ x ∈ (G j).map π, L x ∈ G j ∧ π (L x) = x := by
  induction k with
  | zero =>
    obtain ⟨L,hL⟩ := lift_step π (G b)
    refine ⟨L,fun j hj hj' => ?_⟩
    have : j = b := by omega
    rwa [this]
  | succ k ih =>
    obtain ⟨L,hL⟩ := ih
    let a := b - (k:ℤ)
    let D := (G a).map π
    obtain ⟨W,h⟩ := D.exists_isCompl
    let P := D.projection W h
    obtain ⟨T,hT⟩ := lift_step π (G (a-1))
    refine ⟨L.comp P + T.comp (LinearMap.id - P),?_⟩
    intro j hj hbj x hx
    change L (P x) + T (x - P x) ∈ G j ∧ π (L (P x) + T (x - P x)) = x
    by_cases hja : a ≤ j
    · have hD : x ∈ D := map_mono (hg hja) hx
      have he : P x = x := projection_apply_left h ⟨x,hD⟩
      rw [he,sub_self,map_zero,add_zero]
      exact hL j hja hbj x hx
    · have e : j = a-1 := by dsimp [a] at *; omega
      subst j
      have hp : P x ∈ D := (D.projectionOnto W h x).property
      obtain ⟨hl,he⟩ := hL a le_rfl (by dsimp [a];omega) (P x) hp
      have hle : G a ≤ G (a-1) := hg (by omega)
      obtain ⟨ht,he'⟩ := hT (x-P x) (Submodule.sub_mem _ hx (map_mono hle hp))
      exact ⟨Submodule.add_mem _ (hle hl) ht,by rw [map_add,he,he',add_sub_cancel]⟩

theorem adapted_section (π : V →ₗ[ℂ] Q) (hπ : Function.Surjective π)
    (G : ℤ → Submodule ℂ V) (hg : Antitone G) (N : ℕ)
    (ht : G (-(N:ℤ)) = ⊤) (hb : G ((N:ℤ)+1) = ⊥) :
    ∃ L : Q →ₗ[ℂ] V, Function.RightInverse L π ∧
      ∀ j, ((G j).map π).map L ≤ G j := by
  obtain ⟨L,hL⟩ := lift_range π G hg N (2*N)
  refine ⟨L,fun x => ?_,?_⟩
  · have hx : x ∈ (G (-(N:ℤ))).map π := by
      rw [ht,Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
      exact Submodule.mem_top
    exact (hL _ (by omega) (by omega) x hx).2
  · intro j
    by_cases lo : j ≤ -(N:ℤ)
    · exact le_top.trans (ht ▸ hg lo)
    by_cases hi : (N:ℤ)+1 ≤ j
    · have e : G j = ⊥ := eq_bot_iff.mpr ((hg hi).trans_eq hb)
      simp [e]
    rintro y ⟨x,hx,rfl⟩
    exact (hL j (by omega) (by omega) x hx).1

end AbsoluteHodge.Isolate
