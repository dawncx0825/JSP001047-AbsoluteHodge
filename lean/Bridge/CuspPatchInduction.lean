module

public import Bridge.CuspLocalPatch

/-! Finite covering argument. The induction runs on germs of the whole
relative cycle. In particular each correction is allowed to destroy
the ambient filtration on the residual closed form. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Set
open TopologicalSpace (Opens)
set_option maxHeartbeats 2800000
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    {f : C(D,X)} {hf : ∀ x, HolAt f x}
    {U : Opens X} {α γ φ θ : Form X} {β : Form D} {i p : ℤ}

abbrev res (f : C(D,X)) (hf : ∀ x, HolAt f x) :=
  pullGlobal f (fun x => (hf x).smoothAt)

def CanClear (f : C(D,X)) (hf : ∀ x, HolAt f x) (s : Set D) : Prop :=
  ∀ ⦃i p : ℤ⦄ ⦃α : Form X⦄ ⦃β : Form D⦄, α.HasDeg i → β.HasDeg (i-1) →
    β.IsFil p → d α = 0 → res f hf α = d β →
    ∃ γ φ : Form X, γ.HasDeg (i-1) ∧ φ.HasDeg (i-1) ∧ φ.IsFil p ∧
      (∀ z, γ.EqAt φ (f z)) ∧
      ∀ z, z ∈ s ∨ GermZero f α β z → GermZero f (α - d γ) (β - res f hf γ) z

theorem res_eq (hf : ∀ x, HolAt f x) (h : ∀ z, γ.EqAt φ (f z)) :
    res f hf γ = res f hf φ := by
  apply ext_of_eqAt
  intro z _
  exact (h z).pull trivial trivial Filter.EventuallyEq.rfl

theorem res_zero (hf : ∀ x, HolAt f x) {z : D} (h : ∀ᶠ y in 𝓝 (f z), γ.ZeroAt y) :
    ∀ᶠ y in 𝓝 z, (res f hf γ).ZeroAt y := by
  filter_upwards [f.continuous.continuousAt.eventually h] with y hy
  rw [ZeroAt,← map_zero (res f hf)]
  exact hy.pull trivial trivial Filter.EventuallyEq.rfl

theorem res_diff (hf : ∀ x, HolAt f x) (γ : Form X) : d (res f hf γ) = res f hf (d γ) :=
  d_pull γ

theorem residual_zero (hf : ∀ x, HolAt f x) {z : D}
    (ha : GermZero f α β z) (hg : ∀ᶠ y in 𝓝 (f z), γ.ZeroAt y) :
    GermZero f (α - d γ) (β - res f hf γ) z := by
  constructor
  · filter_upwards [ha.1,eventually_eventually_nhds.mpr hg] with y hy hv
    have e : (d γ).ZeroAt y := by simpa only [map_zero] using eqAt_d hv trivial trivial
    simpa only [sub_zero] using hy.sub e
  · filter_upwards [ha.2,res_zero hf hg] with y hy hv
    simpa only [sub_zero] using hy.sub hv

theorem CanClear.mono {s t : Set D} (h : CanClear f hf s) (e : t ⊆ s) : CanClear f hf t := by
  intro i p α β ha hb fb ca cb
  obtain ⟨a,b,h₁,h₂,h₃,h₄,h₅⟩ := h ha hb fb ca cb
  exact ⟨a,b,h₁,h₂,h₃,h₄,fun z hz => h₅ z (hz.imp_left (fun q => e q))⟩

theorem canClear_empty (hf : ∀ x, HolAt f x) : CanClear f hf ∅ := by
  intro i p α β ha hb fb ca cb
  refine ⟨0,0,hasDeg_zero _,hasDeg_zero _,isFil_zero _,fun _ => eqAt_zero,?_⟩
  intro z hz
  simpa only [map_zero,sub_zero] using hz.resolve_left (notMem_empty _)

theorem CanClear.union {s t : Set D} (h : CanClear f hf s) (g : CanClear f hf t) :
    CanClear f hf (s ∪ t) := by
  intro i p α β ha hb fb ca cb
  obtain ⟨a,b,da,db,fil,e,r⟩ := h ha hb fb ca cb
  have va : (α - d a).HasDeg i := ha.sub (by simpa only [sub_add_cancel] using da.d)
  have vb : (β - res f hf a).HasDeg (i-1) := hb.sub (da.pull _ _)
  have vf : (β - res f hf a).IsFil p := by
    rw [res_eq hf e]
    exact fb.sub (fil.pull (show HolOn f (⊤ : Opens D) from fun x _ => hf x) _)
  have vc : d (α - d a) = 0 := by rw [map_sub,ca,d_d,sub_zero]
  have vd : res f hf (α - d a) = d (β - res f hf a) := by
    rw [map_sub,map_sub,cb,res_diff]
  obtain ⟨u,v,du,dv,fv,e',r'⟩ := g va vb vf vc vd
  refine ⟨a+u,b+v,da.add du,db.add dv,fil.add fv,fun z => (e z).add (e' z),?_⟩
  intro z hz
  rw [map_add,map_add,← sub_sub,← sub_sub]
  apply r' z
  rcases hz with ((hs | ht) | he)
  · exact .inr (r z (.inl hs))
  · exact .inl ht
  · exact .inr (r z (.inr he))

theorem CanClear.finite_cover [CompactSpace D]
    (h : ∀ z : D, ∃ V : Set D, IsOpen V ∧ z ∈ V ∧ CanClear f hf V) :
    CanClear f hf univ := by
  classical
  choose V ho hv hm using h
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x,hv x⟩)
  refine CanClear.mono ?_ hJ
  clear hJ
  induction J using Finset.induction_on with
  | empty =>
    rw [show (⋃ x ∈ (∅ : Finset D), V x) = ∅ by simp]
    exact canClear_empty hf
  | @insert x J _ ih =>
    rw [Finset.set_biUnion_insert]
    exact CanClear.union (hm x) ih

#print axioms CanClear.union
#print axioms CanClear.finite_cover
end AbsoluteHodge.Bridge.Disk.Shore.Compact
