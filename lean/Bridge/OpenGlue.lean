module
public import Bridge.CuspLocalPatch
public import Bridge.CuspCompactSupport

/-! Glue local extensions using scalar cutoffs. Coverage is carried by
a scalar form that is one along the part already covered. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open OAI.NumberTheory.Transcendence Analytic Form
open TopologicalSpace (Opens)
open Set Filter Topology
set_option maxHeartbeats 2100000
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    {f : C(D,X)} {hf : ∀ x, SmoothAt f x}
    {β : Form D} {q p : ℤ} {s t : Set D} {P : Form X → Prop}

def Patch (f : C(D,X)) (hf : ∀ x, SmoothAt f x) (β : Form D) (q p : ℤ)
    (P : Form X → Prop) (s : Set D) : Prop :=
  ∃ θ α : Form X, θ.HasDeg 0 ∧ α.HasDeg q ∧ α.IsFil p ∧ P α ∧
    pullGlobal f hf α = pullGlobal f hf θ * β ∧ ∀ z ∈ s, θ.EqAt (1 : Form X) (f z)

theorem Patch.union (combine : ∀ a b c : Form X, P a → P b → P (a + c * b))
    (A : Patch f hf β q p P s) (B : Patch f hf β q p P t) : Patch f hf β q p P (s ∪ t) := by
  obtain ⟨u,a,du,da,fa,ha,ea,ou⟩ := A
  obtain ⟨v,b,dv,db,fb,hb,eb,ov⟩ := B
  refine ⟨u + (1-u) * v, a + (1-u) * b,du.add ?_,da.add ?_,fa.add (fb.mul_left _),
    combine _ _ _ ha hb,?_,?_⟩
  · simpa using (hasDeg_one.sub du).mul dv
  · simpa using (hasDeg_one.sub du).mul db
  · rw [map_add,map_mul,ea,eb,map_add,map_mul,add_mul,mul_assoc]
  · rintro z (hz|hz)
    · have e := (EqAt.refl (1 : Form X) (f z)).sub (ou z hz)
      simpa only [sub_self,zero_mul,add_zero] using (ou z hz).add (e.mul (EqAt.refl v _))
    · have e := (EqAt.refl u (f z)).add ((EqAt.refl (1-u) _).mul (ov z hz))
      have a : u + (1-u) = 1 := by rw [add_comm,sub_add_cancel]
      erw [mul_one,a] at e
      exact e

theorem Patch.cover [CompactSpace D] (zero : P 0)
    (combine : ∀ a b c : Form X, P a → P b → P (a + c * b))
    (h : ∀ z : D, ∃ V : Set D, IsOpen V ∧ z ∈ V ∧ Patch f hf β q p P V) :
    ∃ α : Form X, α.HasDeg q ∧ α.IsFil p ∧ P α ∧ pullGlobal f hf α = β := by
  classical
  choose V ho hv hm using h
  have aux (J : Finset D) : Patch f hf β q p P (⋃ x ∈ J, V x) := by
    induction J using Finset.induction_on with
    | empty =>
      rw [show (⋃ x ∈ (∅ : Finset D), V x) = ∅ by simp]
      exact ⟨0,0,hasDeg_zero _,hasDeg_zero _,isFil_zero _,zero,
        by rw [map_zero,zero_mul],fun _ hz => hz.elim⟩
    | @insert x J _ ih =>
      rw [Finset.set_biUnion_insert]
      exact Patch.union combine (hm x) ih
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x,hv x⟩)
  obtain ⟨θ,α,dt,da,fa,pa,ea,ot⟩ := aux J
  have eq : pullGlobal f hf θ = 1 := by
    rw [← map_one (pullGlobal f hf)]
    exact ext_of_eqAt fun z _ => (ot z (hJ (mem_univ z))).pull trivial trivial EventuallyEq.rfl
  rw [eq,one_mul] at ea
  exact ⟨α,da,fa,pa,ea⟩

#print axioms Patch.cover
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
