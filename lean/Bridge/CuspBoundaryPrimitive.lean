module

public import Bridge.CuspPatchInduction

/-! A primitive on a neighborhood of a compact holomorphically embedded
boundary. In addition to its boundary pullback, we control its full tensor
values by a global form in the original Hodge step. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Set
open TopologicalSpace (Opens)
set_option maxHeartbeats 2600000
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    {f : C(D,X)} {hf : ∀ x, HolAt f x}
    {U : Opens X} {α γ φ θ : Form X} {β : Form D} {i p : ℤ}

theorem clear_chart [CManifold X] (hf : ∀ x, HolAt f x) (R : Retraction f U)
    {k : Set X} (hc : IsClosed k) (hsub : k ⊆ U)
    (hs : θ.SupportedIn k) (ht : θ.HasDeg 0) :
    CanClear f hf {z | f z ∈ U ∧ ∀ᶠ y in 𝓝 (f z), θ.EqAt (1 : Form X) y} := by
  intro i p α β ha hb fb ca cb
  obtain ⟨a,b,da,db,fil,e,pa,loc,pres⟩ :=
    R.patch ha hb fb ca (hf := fun x => (hf x).smoothAt) cb hc hsub hs ht
  refine ⟨a,b,da,db,fil,e,?_⟩
  intro z hz
  rcases hz with h | h
  · obtain ⟨hu,ho⟩ := h
    constructor
    · filter_upwards [U.isOpen.eventually_mem hu,eventually_eventually_nhds.mpr ho] with y hy he
      simpa only [sub_self] using (EqAt.refl α y).sub (loc y hy he)
    · change ∀ᶠ y in 𝓝 z, (β - pullGlobal f (fun x => (hf x).smoothAt) a).ZeroAt y
      rw [pa]
      filter_upwards [f.continuous.continuousAt.eventually ho] with y hy
      have hp : (res f hf θ).EqAt (res f hf 1) y :=
        hy.pull trivial trivial Filter.EventuallyEq.rfl
      rw [map_one] at hp
      simpa only [res,one_mul,sub_self] using (EqAt.refl β y).sub (hp.mul (EqAt.refl β y))
  · exact residual_zero hf h (pres z h)

theorem clear_boundary [CManifold X] [T2Space X] [CompactSpace D]
    (h : HolEmbedding f) : CanClear f h.holAt univ := by
  apply CanClear.finite_cover
  intro z
  obtain ⟨U,hU,⟨R⟩⟩ := exists_retraction h z
  have m : (U : Set X) ∈ 𝓝ˢ ({f z} : Set X) :=
    U.isOpen.mem_nhdsSet.mpr (singleton_subset_iff.mpr hU)
  obtain ⟨θ,ht,one,k,sub,hk,hs⟩ := cutoff_form isCompact_singleton m
  refine ⟨{z | f z ∈ U ∧ ∀ᶠ y in 𝓝 (f z), θ.EqAt (1 : Form X) y},?_,⟨hU,eventually_nhdsSet_iff_forall.mp one (f z) rfl⟩,
    clear_chart h.holAt R hk.isClosed sub hs ht⟩
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  exact f.continuous.continuousAt.preimage_mem_nhds
    (inter_mem (U.isOpen.mem_nhds hy.1) (eventually_eventually_nhds.mpr hy.2))

theorem boundary_primitive [CManifold X] [T2Space X] [CompactSpace D]
    (h : HolEmbedding f) (ha : α.HasDeg i) (hb : β.HasDeg (i-1)) (fb : β.IsFil p)
    (ca : d α = 0) (cb : res f h.holAt α = d β) :
    ∃ γ φ : Form X, γ.HasDeg (i-1) ∧ φ.HasDeg (i-1) ∧ φ.IsFil p ∧
      (∀ z, γ.EqAt φ (f z)) ∧ res f h.holAt γ = β ∧
      (∀ᶠ x in 𝓝ˢ (range f), (d γ).EqAt α x) := by
  obtain ⟨a,b,da,db,fil,e,r⟩ := clear_boundary h ha hb fb ca cb
  have hz (z) := r z (.inl (mem_univ _))
  refine ⟨a,b,da,db,fil,e,?_,?_⟩
  · symm
    apply sub_eq_zero.mp
    apply ext_of_eqAt
    exact fun z _ => (hz z).2.self_of_nhds
  · apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨z,rfl⟩
    filter_upwards [(hz z).1] with y hy
    intro n q t hq sm
    have v := hy hq sm
    rw [eval_sub,eval_zero] at v
    exact (sub_eq_zero.mp v).symm

#print axioms clear_boundary
#print axioms boundary_primitive
end AbsoluteHodge.Bridge.Disk.Shore.Compact
