module
public import Bridge.PathProper

/-! A convenient form of properness for a degenerating family. A bound on
every convergent net of moving points is uniform on the moving fibers. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Off
open Filter Topology
set_option maxHeartbeats 900000

theorem eventually_proper {T X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter T} {q : T → Y} {a : Y} (hq : Tendsto q l (𝓝 a))
    {p : X → Y} (hp : IsProperMap p) {D : T → Type} (z : ∀ t, D t → X)
    (proj : ∀ t d, p (z t d) = q t) (P : ∀ t, D t → Prop)
    (h : ∀ {J : Type} (L : Filter J) [L.NeBot] (t : J → T) (d : ∀ j, D (t j)) (x : X),
      p x = a → Tendsto t L l → Tendsto (fun j => z (t j) (d j)) L (𝓝 x) →
      ∀ᶠ j in L, P (t j) (d j)) : ∀ᶠ t in l, ∀ d, P t d := by
  classical
  by_contra bad
  let J := {v : (Σ t, D t) // ¬ P v.1 v.2}
  let t : J → T := fun j => j.val.1
  let d : ∀ j, D (t j) := fun j => j.val.2
  let f : J → X := fun j => z (t j) (d j)
  have : (comap t l).NeBot := by
    apply comap_neBot
    intro s hs
    by_contra no
    apply bad
    filter_upwards [hs] with u hu v
    exact Classical.byContradiction fun hv => no ⟨⟨⟨u,v⟩,hv⟩,hu⟩
  let u := Ultrafilter.of (comap t l)
  have ht : Tendsto t (u : Filter J) l := tendsto_comap.mono_left (Ultrafilter.of_le _)
  have ha : Tendsto p (u.map f : Filter X) (𝓝 a) := by
    apply tendsto_map'_iff.mpr
    have eq : p ∘ f = q ∘ t := funext fun j => proj (t j) (d j)
    rw [eq]
    exact hq.comp ht
  obtain ⟨x,hx,e⟩ := (isProperMap_iff_ultrafilter.mp hp).2 ha
  have hf : Tendsto f (u : Filter J) (𝓝 x) := by rw [Ultrafilter.coe_map] at e; exact e
  obtain ⟨j,hj⟩ := (h (u : Filter J) t d x hx ht hf).exists
  exact j.property hj

#print axioms eventually_proper
end AbsoluteHodge.Bridge.Affine.Pencil.Off
