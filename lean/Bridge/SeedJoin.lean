module
public import Bridge.SeedHall
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.AnalyticLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-! Two points of a connected set of solutions lift to one component
and are joined inside every open neighborhood of that set. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems

private theorem join_open {X T : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [TopologicalSpace T] [PreconnectedSpace T] {f : T → X} (hf : Continuous f)
    {V : Set X} (hv : IsOpen V) (h : ∀ t, f t ∈ V) (a b : T) :
    JoinedIn V (f a) (f b) := by
  let P (t : T) := JoinedIn V (f a) (f t)
  have lc : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro t
    filter_upwards [hf.continuousAt (pathComponentIn_mem_nhds (hv.mem_nhds (h t)))] with s hs
    have he : JoinedIn V (f t) (f s) := hs
    exact propext ⟨fun hh => hh.trans he.symm,fun hh => hh.trans he⟩
  exact (lc.apply_eq_of_preconnectedSpace a b).mp (JoinedIn.refl (h a))

variable {ι σ : Type} [Fintype ι] {idx : σ → ι} {e : Equations idx}

/-- The lifted point exists on the original component for each tuple of
the preconnected family. Its path is constrained to the inverse image
of the chosen open set V. No path connectivity in U is assumed. -/
theorem skin_join (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ)
    (U : Set (ι → ℂ)) (hy : y ∘ S.Z.b ∈ U) (hc : IsPreconnected U)
    (hs : ∀ b ∈ U, e.Solves (b ∘ idx) b)
    (V : Set (ι → ℂ)) (hv : IsOpen V) (huv : U ⊆ V) {b : ι → ℂ} (hb : b ∈ U) :
    ∃ p : S.Z.A →ₐ[S.E] ℂ, p ∘ S.Z.b = b ∧
      JoinedIn {u : (skinHall S y).Pt | u ∘ S.Z.b ∈ V} (skinPt S y y) (skinPt S y p) := by
  let a : U := ⟨y ∘ S.Z.b,hy⟩
  let t : U := ⟨b,hb⟩
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  obtain ⟨p,hp,hcont⟩ := S.Z.face.lift_continuous (b := fun x : U => x.val)
    continuous_subtype_val (fun x => hs x.val x.property) a y rfl
  have ha : p a = y := S.Z.face.ext (hp a)
  let f : U → (skinHall S y).Pt := fun x => skinPt S y (p x)
  have hf : Continuous f := (Sol.continuous_iff _).mpr hcont
  let W := {u : (skinHall S y).Pt | u ∘ S.Z.b ∈ V}
  have hw : IsOpen W := hv.preimage (show Continuous
      (fun u : (skinHall S y).Pt => u ∘ S.Z.b) from
        continuous_pi fun j => Sol.continuous_apply (A := (skinHall S y).A) (S.Z.b j))
  have hfw (x : U) : f x ∈ W := by
    change p x ∘ S.Z.b ∈ V
    rw [hp x]
    exact huv x.property
  have hj := join_open hf hw hfw a t
  have he : f a = skinPt S y y := congrArg (skinPt S y) ha
  rw [he] at hj
  exact ⟨p t,hp t,hj⟩

end AbsoluteHodge.Bridge.SeedRetention
