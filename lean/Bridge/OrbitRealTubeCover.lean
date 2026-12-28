module
public import Bridge.OrbitRealTubeTrack

/-! On every ordinary parameter the moving hypersurface maps onto
the whole fiber of the denominator-cleared equation. The base locus
is independent of the parameter. -/
@[expose] public noncomputable section
set_option maxHeartbeats 660000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)
    {c : Bubble σ}

def locus (A : Trial F σ) (c : Bubble σ) (z : ℂ) : Set (F.X.pt ratCx) :=
  {x | ¬IsUnit (naive A c (joinPt x.val (evaluate z)).support)}

def fixedSet (A : Trial F σ) : Set (F.X.pt ratCx) :=
  {x | x.val.support ∉ F.U ∧ x.val.eval A.g = 0}

theorem locus_zero (A : Trial F σ) (j : Arc.BoundaryJet c) (x : F.X.pt ratCx) :
    x ∈ locus A c 0 ↔ x.val.support ∉ F.U := by
  unfold locus
  rw [Set.mem_ofPred_eq,join_zero,support_pt,← isUnit_rawMap,central_support A j]

theorem high_zero {g : F.X.X.Raw} (h : High F g)
    {x : F.X.X.pt ℂ} (hx : x.support ∉ F.U) : x.eval g = 0 := by
  have hm : g x.support ∈ RingHom.ker x.evalOs ^ 2 := by
    rw [x.ker_evalOs_eq_maximalIdeal]
    exact h _ hx
  exact Ideal.pow_le_self (by decide : 2 ≠ 0) hm

theorem fixed_iff (A : Trial F σ) {z : ℂ} (ne : aeval z c.Q ≠ 0)
    {x : F.X.pt ratCx} (hx : x.val.support ∉ F.U) :
    x ∈ locus A c z ↔ x.val.eval A.g = 0 := by
  let y := (P.coordinates σ).symm (c.val z)
  have e : P.coordinates σ y = c.val z := (P.coordinates σ).apply_symm_apply _
  unfold locus
  rw [Set.mem_ofPred_eq,← eval_ne_zero_iff,not_ne_iff,matching_eval A _ c e ne,
    mul_eq_zero,or_iff_right ne]
  simp only [Seed.equation,Seed.eqn,one_mul,map_sub,map_add,map_sum,map_mul,
    ← eval_pt,first,second,high_zero A.high_b hx,high_zero (A.high_h _) hx,mul_zero,
    Finset.sum_const_zero,add_zero,sub_zero]

variable [Analytic.Connectivity] [AnalyticMoves]

theorem cover {z : ℂ} (h : z ∈ c.safe D.good) (x : F.X.pt ratCx) (hx : x ∈ locus A c z) :
    ∃ y : D.family.Y (D.pick h), D.family.p.an ratCx y.val = x := by
  let t := (P.coordinates σ).symm (c.val z)
  have e : P.coordinates σ t = c.val z := (P.coordinates σ).apply_symm_apply _
  unfold locus at hx
  rw [Set.mem_ofPred_eq,← eval_ne_zero_iff,not_ne_iff,matching_eval A _ c e h.1,
    mul_eq_zero,or_iff_right h.1,← A.equation.mem_range_pt_iff] at hx
  obtain ⟨y,hy⟩ := hx
  have a : A.p.pt y = x.val := by
    rw [← prod.lift_fst A.p A.f,pt_comp,hy,first]
  have b : A.f.pt y = t := by
    rw [← prod.lift_snd A.p A.f,pt_comp,hy,second]
  let v : A.S.pt ratCx := ⟨y,Subsingleton.elim ..⟩
  exact ⟨⟨v,(congrArg (P.coordinates σ) b).trans e⟩,Subtype.ext a⟩

theorem family_embedding :
    IsEmbedding (fun x : D.family.S.pt ratCx => (D.family.p.an ratCx x,D.family.f x)) := by
  have := A.equation.closed
  let k (x : F.X.pt ratCx × ((σ → ℂ) × ℂ)) := (x.1.val,(P.coordinates σ).symm x.2)
  have ck : Continuous k := (continuous_subtype_val.comp continuous_fst).prodMk
    ((P.coordinates σ).symm.continuous.comp continuous_snd)
  refine IsEmbedding.of_comp ((D.family.p.an ratCx).continuous.prodMk D.family.f.continuous) ck ?_
  have eq : k ∘ (fun x : D.family.S.pt ratCx => (D.family.p.an ratCx x,D.family.f x)) =
      Scheme.pt.prodHomeomorph F.X.X (P σ) ∘ (prod.lift A.p A.f).pt ∘ Subtype.val := by
    funext x
    change (A.p.pt x.val,(P.coordinates σ).symm (P.coordinates σ (A.f.pt x.val))) =
      (Scheme.Hom.pt prod.fst _,Scheme.Hom.pt prod.snd _)
    erw [Homeomorph.symm_apply_apply,← pt_comp _ prod.fst,← pt_comp _ prod.snd,
      prod.lift_fst,prod.lift_snd]
  erw [eq]
  exact (Homeomorph.isEmbedding _).comp ((prod.lift A.p A.f).isEmbedding_pt.comp .subtypeVal)

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
