module

public import Bridge.CuspRelativeCut

/-! Smooth cutoff on an arbitrarily small neighborhood of a compact
boundary.  Both the representative and the filtered comparison form
are supported on a common compact subset of the open complement. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Set
open TopologicalSpace (Opens)
set_option maxHeartbeats 2200000
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    {i p : ℤ} {f : C(D,X)} {hf : ∀ x, SmoothAt f x}
    {α γ φ θ : Form X} {β : Form D}

theorem cutoff_form [HasBump X] {s t : Set X} (hs : IsCompact s) (ht : t ∈ 𝓝ˢ s) :
    ∃ θ : Form X, θ.HasDeg 0 ∧ (∀ᶠ x in 𝓝ˢ s, θ.EqAt (1 : Form X) x) ∧
      ∃ k ⊆ t, IsCompact k ∧ θ.SupportedIn k := by
  obtain ⟨g,hg,sub,cpt,-,eq⟩ := exists_bump_compact hs ht
  have h : SmoothOn (fun x => (g x : ℂ)) (⊤ : Opens X) := fun x _ => (hg x).ofReal
  refine ⟨ofFun _ h,hasDeg_ofFun h,?_,tsupport g,sub,cpt,?_⟩
  · filter_upwards [eq] with x hx
    rw [(hasDeg_ofFun h).eqAt_iff hasDeg_one,value_ofFun (show x ∈ (⊤ : Opens X) from trivial),value_one (show x ∈ (⊤ : Opens X) from trivial)]
    simp [show g x = 1 from hx]
  · intro x hx
    have e : g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    rw [ZeroAt,(hasDeg_ofFun h).eqAt_iff (hasDeg_zero _),value_ofFun (show x ∈ (⊤ : Opens X) from trivial),value_zero,e]
    simp

theorem eq_on_support {u v : Form X} {k : Set X} (ht : θ.SupportedIn k)
    (h : ∀ x ∈ k, u.EqAt v x) : θ * u = θ * v := by
  refine ext_of_eqAt fun x _ => ?_
  by_cases hx : x ∈ k
  · exact (EqAt.refl _ _).mul (h x hx)
  · exact ((ht x hx).mul (EqAt.refl u x)).trans
      (by simpa only [zero_mul] using ((ht x hx).mul (EqAt.refl v x)).symm)

theorem pull_one (hf : ∀ x, SmoothAt f x) (ht : ∀ᶠ x in 𝓝ˢ (range f), θ.EqAt (1 : Form X) x) :
    pullGlobal f hf θ = 1 := by
  rw [← map_one (pullGlobal f hf)]
  refine ext_of_eqAt fun x _ => ?_
  have h := (eventually_nhdsSet_iff_forall.mp ht (f x) ⟨x,rfl⟩).self_of_nhds
  exact h.pull trivial trivial Filter.EventuallyEq.rfl

theorem compact_cut [CompactSpace X] [CompactSpace D] [T2Space X] [HasBump X]
    (ha : α.HasDeg i) (hα : d α = 0) (hβ : pullGlobal f hf α = d β)
    (fa : α.IsFil p) (hg : γ.HasDeg (i-1)) (gb : pullGlobal f hf γ = β)
    (dg : ∀ᶠ x in 𝓝ˢ (range f), (d γ).EqAt α x)
    (hp : φ.HasDeg (i-1)) (fp : φ.IsFil p)
    {t : Set X} (ht : t ∈ 𝓝ˢ (range f)) :
    ∃ (a b θ : Form X) (k l : Set X), a.HasDeg i ∧ b.HasDeg i ∧
      d a = 0 ∧ b.IsFil p ∧
      relIntegralClass f hf i a 0 = relIntegralClass f hf i α β ∧
      IsCompact k ∧ Disjoint k (range f) ∧ a.SupportedIn k ∧ b.SupportedIn k ∧
      IsCompact l ∧ l ⊆ t ∧ θ.SupportedIn l ∧
      a - b = d θ * (φ - γ) := by
  obtain ⟨θ,hθ,h1,l,hl,cl,sl⟩ := cutoff_form (isCompact_range f.continuous)
    (inter_mem ht dg)
  let v := {x : X | (∀ᶠ y in 𝓝 x, θ.EqAt (1 : Form X) y) ∧ (∀ᶠ y in 𝓝 x, (d γ).EqAt α y)}
  have vo : IsOpen v := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact inter_mem (eventually_eventually_nhds.mpr hx.1)
      (eventually_eventually_nhds.mpr hx.2)
  have sub : range f ⊆ v := fun x hx =>
    ⟨eventually_nhdsSet_iff_forall.mp h1 x hx,eventually_nhdsSet_iff_forall.mp dg x hx⟩
  refine ⟨cutForm θ α γ,filteredCut θ α φ,θ,vᶜ,l,cut_degree ha hg hθ,
    filteredCut_degree ha hp hθ,cut_closed hα,filteredCut_flag fa fp,
    cut_relative i hα hβ gb (pull_one hf h1),vo.isClosed_compl.isCompact,
    disjoint_left.mpr (fun _ h h' => h (sub h')),?_,?_,cl,
    fun _ h => (hl h).1,sl,cut_defect hθ (eq_on_support sl (fun _ h => (hl h).2))⟩
  · intro x hx
    have h : x ∈ v := not_not.mp hx
    exact (cut_vanish (φ := φ) h.2.self_of_nhds h.1).1
  · intro x hx
    have h : x ∈ v := not_not.mp hx
    exact (cut_vanish (γ := γ) h.2.self_of_nhds h.1).2

#print axioms compact_cut
end AbsoluteHodge.Bridge.Disk.Shore.Compact
