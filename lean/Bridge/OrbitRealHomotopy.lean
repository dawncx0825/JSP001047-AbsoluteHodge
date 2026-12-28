module
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubbleLarge
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubbleApprox

/-! Capture of prescribed monodromy loops survives small continuous
deformations of the parameter map on a compact set. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Filter Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Curves Path.Homotopic.Quotient
open scoped unitInterval

variable {S W J : Type} [TopologicalSpace S] [TopologicalSpace W]

theorem capture_homotopy {x : W} {γ : J → πpath x x} {g f : C(S,W)}
    (h : Captures g γ) (H : g.Homotopy f) : Captures f γ := by
  obtain ⟨a,p,r⟩ := h
  refine ⟨a,p.trans (mk (H.evalAt a)),fun j => ?_⟩
  obtain ⟨q,hq⟩ := r j
  obtain ⟨q,rfl⟩ := mk_surjective q
  refine ⟨mk q,?_⟩
  have e : (mk (H.evalAt a)).trans ((mk q).map f) = ((mk q).map g).trans (mk (H.evalAt a)) := by
    apply path_square (q.map g.continuous) (q.map f.continuous)
      (H.evalAt a) (H.evalAt a) ⟨fun u => H (u.1,q u.2),by fun_prop⟩
    · intro t
      exact H.apply_zero _
    · intro t
      exact H.apply_one _
    · intro t
      change H (t,q 0) = H (t,a)
      rw [q.source]
    · intro t
      change H (t,q 1) = H (t,a)
      rw [q.target]
  rw [trans_assoc,e,← trans_assoc,hq,trans_assoc]

variable [CompactSpace S]

theorem capture_deform {U : Set W} (ho : IsOpen U) {x : U} {γ : J → πpath x x}
    {g : C(S,U)} (h : Captures g γ) (F : C(ℂ × S,W))
    (h0 : ∀ a, F (0,a) = g a) :
    ∀ᶠ ε in 𝓝 (0:ℂ), ∃ f : C(S,U), (∀ a, (f a).val = F (ε,a)) ∧ Captures f γ := by
  let G : C(ℂ × (I × S),W) :=
    ⟨fun z => F ((z.2.1.val : ℂ) * z.1,z.2.2),by fun_prop⟩
  obtain ⟨V,T,hV,_,hv,ht,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℂ))) (isCompact_univ (X := I × S))
    (ho.preimage G.continuous) (by
      rintro ⟨z,t,a⟩ ⟨rfl : z = 0,_⟩
      change F ((t.val : ℂ) * 0,a) ∈ U
      rw [mul_zero,h0]
      exact (g a).property)
  filter_upwards [hV.mem_nhds (hv (Set.mem_singleton _))] with ε he
  let L : C(I × S,U) :=
    ⟨fun u => ⟨G (ε,u),sub ⟨he,ht trivial⟩⟩,by fun_prop⟩
  let f : C(S,U) := ⟨fun a => L (1,a),by fun_prop⟩
  refine ⟨f,fun a => ?_,capture_homotopy h ⟨L,?_,fun a => rfl⟩⟩
  · change F (((1:I).val : ℂ) * ε,a) = _
    simp
  · intro a
    apply Subtype.ext
    change F (((0:I).val : ℂ) * ε,a) = _
    simp [h0]

end AbsoluteHodge.Bridge.Disk
