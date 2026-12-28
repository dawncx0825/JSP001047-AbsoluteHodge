module
public import Bridge.CuspSNCSmall

/-! A finite smooth partition as degree zero forms, with closed
supports subordinate to the chosen open cover. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic Form
open Set Filter Topology
open TopologicalSpace (Opens)
set_option maxHeartbeats 3000000
variable {X : Type} [TopologicalSpace X] [Plots X] [T2Space X] [CompactSpace X] [HasBump X]

theorem subordinate {I : Type} [Fintype I] (U : I → Opens X)
    (cov : (univ : Set X) ⊆ ⋃ i, (U i : Set X)) :
    ∃ θ : I → Form X, (∀ i, (θ i).HasDeg 0) ∧
      (∀ i, ∃ S, IsClosed S ∧ S ⊆ (U i : Set X) ∧ (θ i).SupportedIn S) ∧
      ∑ i, θ i = 1 := by
  obtain ⟨f,hf,sub⟩ := exists_partition isClosed_univ (fun i => (U i : Set X))
    (fun i => (U i).isOpen) cov
  have h (i) : SmoothOn (fun x => (f i x : ℂ)) (⊤ : Opens X) :=
    fun x _ => (hf i x).ofReal
  let θ := fun i => ofFun _ (h i)
  have dθ (i) : (θ i).HasDeg 0 := hasDeg_ofFun (h i)
  refine ⟨θ,dθ,fun i => ⟨tsupport (f i),isClosed_tsupport _,sub i,?_⟩,?_⟩
  · intro x hx
    have e : f i x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    rw [ZeroAt,(dθ i).eqAt_iff (hasDeg_zero _),value_zero]
    exact (value_ofFun (hf := h i) (show x ∈ (⊤ : Opens X) from trivial)).trans
      (by rw [e,Complex.ofReal_zero])
  · apply (hasDeg_sum (s := Finset.univ) (f := θ) (fun i _ => dθ i)).ext hasDeg_one
    intro x hx
    rw [value_sum,value_one hx]
    have eq (i) : (θ i).value x = (f i x : ℂ) := value_ofFun (hf := h i) hx
    simp_rw [eq]
    have e := f.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at e
    rw [← Complex.ofReal_sum,e,Complex.ofReal_one]

theorem finite_windows (G : Opens X → Prop) (h : ∀ x : X, ∃ U, x ∈ U ∧ G U) :
    ∃ (I : Type) (_ : Fintype I) (U : I → Opens X),
      (∀ i, G (U i)) ∧ (univ : Set X) ⊆ ⋃ i, (U i : Set X) := by
  classical
  choose V hV gV using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x,hV x⟩)
  refine ⟨s,inferInstance,fun i => V i.val,fun i => gV i.val,fun x hx => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

#print axioms subordinate
#print axioms finite_windows
end AbsoluteHodge.Bridge.Disk.Shore.SNC
