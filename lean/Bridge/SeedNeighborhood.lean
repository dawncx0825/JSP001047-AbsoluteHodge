module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns

/-! A finite set of algebra generators controls the pointwise topology
on the set of complex points of an affine base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems

theorem generators_embedding {W : Hall} {ι : Type} {g : ι → W.A}
    (hg : Generates W g) : IsEmbedding (fun x : W.Pt => x ∘ g) := by
  have h (b : W.A) : ∃ f : (ι → ℂ) → ℂ, Continuous f ∧ ∀ x : W.Pt, f (x ∘ g) = x b := by
    have hb : b ∈ Algebra.adjoin W.E (Set.range g) := hg.ge (Algebra.mem_top ..)
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i,rfl⟩ := hb
      exact ⟨_,continuous_apply i,fun _ => rfl⟩
    | algebraMap r =>
      exact ⟨_,continuous_const,fun x => (x.commutes r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨f,hf,he⟩ := hx
      obtain ⟨t,ht,ht'⟩ := hy
      exact ⟨_,hf.add ht,fun z => by simp [he,ht']⟩
    | mul x y _ _ hx hy =>
      obtain ⟨f,hf,he⟩ := hx
      obtain ⟨t,ht,ht'⟩ := hy
      exact ⟨_,hf.mul ht,fun z => by simp [he,ht']⟩
  choose f hf he using h
  let G := fun y : ι → ℂ => fun b => f b y
  have hc : Continuous G := continuous_pi hf
  have hcoord : Continuous (fun x : W.Pt => x ∘ g) :=
    continuous_pi fun i => Sol.continuous_apply (g i)
  apply IsEmbedding.of_comp hcoord hc
  rw [show G ∘ (fun x : W.Pt => x ∘ g) = (fun x : W.Pt => (x : W.A → ℂ))
      from funext fun x => funext fun b => he b x]
  exact Sol.isEmbedding

theorem generators_nhds {W : Hall} {ι : Type} [Fintype ι] {g : ι → W.A}
    (hg : Generates W g) {U : Set W.Pt} (hu : U ∈ 𝓝 W.a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : W.Pt, ‖x ∘ g - W.a ∘ g‖ < ε → x ∈ U := by
  rw [(generators_embedding hg).nhds_eq_comap] at hu
  obtain ⟨s,hs,he⟩ := mem_comap.mp hu
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨ε,hε,fun x hx => he (hb (Metric.mem_ball.mpr (by rw [dist_eq_norm];exact hx)))⟩

end AbsoluteHodge.Bridge.SeedRetention
