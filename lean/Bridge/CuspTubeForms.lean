module
public import Bridge.CuspCompactSupport

/-! On the ambient smooth space cut off a pullback to isolate the zero
section from the other components of the central fiber. Its derivative
vanishes throughout a neighborhood of the entire central fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form
open Filter Topology Set
set_option maxHeartbeats 2300000
variable {X Y Z : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    [TopologicalSpace Z] [Plots Z] {α : Form X} {θ : Form Y}
    {k : Set X} {L : Set Y} {i p : ℤ}

theorem pull_global_comp {f : C(X,Y)} {g : C(Y,Z)} {h : C(X,Z)}
    (hf : ∀ x, SmoothAt f x) (hg : ∀ y, SmoothAt g y) (hh : ∀ x, SmoothAt h x)
    (e : g.comp f = h) (a : Form Z) :
    pullGlobal f hf (pullGlobal g hg a) = pullGlobal h hh a := by
  subst h
  exact (Form.pull_comp (U := ⊤) (V := ⊤) (W := ⊤) g (fun x _ => hg x)
    (fun _ _ => trivial) f (fun x _ => hf x) (fun _ _ => trivial) a).symm

theorem pull_global_zero {f : C(Y,X)} (hf : ∀ y, SmoothAt f y)
    {y : Y} (h : α.ZeroAt (f y)) : (pullGlobal f hf α).ZeroAt y := by
  rw [ZeroAt,← map_zero (pullGlobal f hf)]
  exact h.pull trivial trivial Filter.EventuallyEq.rfl

theorem pull_global_deg {f : C(Y,X)} (hf : ∀ y, SmoothAt f y)
    (ha : α.HasDeg i) : (pullGlobal f hf α).HasDeg i :=
  ha.pull (f := f) (fun y _ => hf y) (fun _ _ => trivial)

theorem pull_global_fil {f : C(Y,X)} (hf : ∀ y, HolAt f y)
    (ha : α.IsFil p) : (pullGlobal f (fun y => (hf y).smoothAt) α).IsFil p :=
  ha.pull (f := f) (fun y _ => hf y) (fun _ _ => trivial)

theorem cutoff_section {σ : C(X,Y)} {π : C(Y,X)}
    (hs : ∀ x, SmoothAt σ x) (hp : ∀ y, SmoothAt π y) (e : π.comp σ = ContinuousMap.id X)
    (ha : α.SupportedIn k) (ht : ∀ᶠ y in 𝓝ˢ (σ '' k), θ.EqAt (1 : Form Y) y) :
    pullGlobal σ hs (θ * pullGlobal π hp α) = α := by
  have h : pullGlobal σ hs (pullGlobal π hp α) = α :=
    (pull_global_comp hs hp (fun _ => regAt_id) e α).trans (Form.pull_id _)
  rw [map_mul,h]
  refine ext_of_eqAt fun x _ => ?_
  by_cases hx : x ∈ k
  · have g := (eventually_nhdsSet_iff_forall.mp ht (σ x) ⟨x,hx,rfl⟩).self_of_nhds
    have q : (pullGlobal σ hs θ).EqAt (pullGlobal σ hs 1) x :=
      g.pull trivial trivial Filter.EventuallyEq.rfl
    simpa only [map_one,one_mul] using q.mul (EqAt.refl α x)
  · have q := ha x hx
    exact (by simpa only [mul_zero] using (EqAt.refl (pullGlobal σ hs θ) x).mul q :
      (pullGlobal σ hs θ * α).ZeroAt x).trans q.symm

theorem cutoff_tube [HasBump Y] [T2Space X] [T2Space Y]
    {σ : C(X,Y)} {π : C(Y,X)}
    (hs : ∀ x, SmoothAt σ x) (hp : ∀ y, SmoothAt π y) (e : π.comp σ = ContinuousMap.id X)
    (hc : IsCompact k) (ha : α.SupportedIn k) (ca : d α = 0)
    {B : Set Y} (hB : IsClosed B) (dis : Disjoint (σ '' k) B) :
    ∃ (θ : Form Y) (U S : Set Y), θ.HasDeg 0 ∧ IsOpen U ∧ IsOpen S ∧
      range σ ⊆ U ∧ B ⊆ S ∧ S ⊆ U ∧
      (∀ x ∈ U, (d (θ * pullGlobal π hp α)).ZeroAt x) ∧
      (∀ x ∈ S, θ.ZeroAt x) ∧ pullGlobal σ hs (θ * pullGlobal π hp α) = α := by
  obtain ⟨t,dt,one,l,sub,cl,sl⟩ := cutoff_form (hc.image σ.continuous)
    (hB.isOpen_compl.mem_nhdsSet.mpr (disjoint_left.mp dis))
  let V : Set Y := {y | ∀ᶠ w in 𝓝 y, t.EqAt (1 : Form Y) w}
  have vo : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hv => eventually_eventually_nhds.mpr hv
  have wo := (hc.isClosed.isOpen_compl.preimage π.continuous)
  have lo := cl.isClosed.isOpen_compl
  refine ⟨t,V ∪ π ⁻¹' kᶜ ∪ lᶜ,lᶜ,dt,(vo.union wo).union lo,lo,?_,?_,
    subset_union_right,?_,fun x hx => sl x hx,cutoff_section hs hp e ha one⟩
  · rintro _ ⟨x,rfl⟩
    by_cases h : x ∈ k
    · exact .inl (.inl (eventually_nhdsSet_iff_forall.mp one (σ x) ⟨x,h,rfl⟩))
    · exact .inl (.inr (show π (σ x) ∉ k from
        (show x = π (σ x) from (DFunLike.congr_fun e x).symm) ▸ h))
  · exact fun _ hb hl => sub hl hb
  · have cp : d (pullGlobal π hp α) = 0 :=
      (show d (pullGlobal π hp α) = pullGlobal π hp (d α) from d_pull α).trans
        (by rw [ca,map_zero])
    rintro x ((hx|hx)|hx)
    · have q : ∀ᶠ y in 𝓝 x, (t * pullGlobal π hp α).EqAt (pullGlobal π hp α) y := by
        filter_upwards [show ∀ᶠ y in 𝓝 x, t.EqAt (1 : Form Y) y from hx] with y hy
        simpa only [one_mul] using hy.mul (EqAt.refl (pullGlobal π hp α) y)
      simpa only [cp] using eqAt_d q trivial trivial
    · have q : ∀ᶠ y in 𝓝 x, (t * pullGlobal π hp α).ZeroAt y := by
        filter_upwards [wo.eventually_mem hx] with y hy
        simpa only [mul_zero] using (EqAt.refl t y).mul
          (pull_global_zero hp (y := y) (ha (π y) hy))
      simpa only [map_zero] using eqAt_d q trivial trivial
    · have q : ∀ᶠ y in 𝓝 x, (t * pullGlobal π hp α).ZeroAt y := by
        filter_upwards [lo.eventually_mem hx] with y hy
        simpa only [zero_mul] using (sl y hy).mul (EqAt.refl (pullGlobal π hp α) y)
      simpa only [map_zero] using eqAt_d q trivial trivial

#print axioms cutoff_tube
end AbsoluteHodge.Bridge.Disk.Shore.Compact
