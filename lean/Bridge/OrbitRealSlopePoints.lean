module
public import Bridge.OrbitRealSlopeGlobal

/-! The omitted subset on each finite fiber near zero is exactly
the common locus of the two distinguished sections. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt SFT Topology
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ}
    {c : Bubble σ} (j : Arc.BoundaryJet c) {x : F.X.pt ratCx} {z : ℂ}

theorem param_read (x : F.X.pt ratCx) (z : ℂ) (p : ℚ[X]) :
    (joinPt x.val (evaluate z)).eval (param F p) = aeval z p := by
  rw [param,eval_spCoord,second,evaluate,Sp.toRingHom_pt]
  rfl

theorem slope_edge (A : Trial F σ) (hz : x.val.support ∉ F.U) (z : ℂ) :
    (joinPt x.val (evaluate z)).eval (slope A j) = aeval z j.q * x.val.eval A.g := by
  simp only [slope,Seed.eqn,map_sub,map_add,map_sum,map_mul,param_read,
    ← eval_pt,first,high_zero A.high_b hz,high_zero (A.high_h _) hz,mul_zero,
    Finset.sum_const_zero,add_zero,sub_zero]

include j in
theorem locus_edge (A : Trial F σ) :
    fixedSet A ⊆ locus A c z := by
  intro x hx
  have hz : x.val.support ∉ F.U := hx.1
  have hg : x.val.eval A.g = 0 := hx.2
  rw [locus,Set.mem_ofPred_eq,← eval_ne_zero_iff,not_ne_iff,naive_eq A j,
    map_sub,map_mul,map_mul,slope_edge j A hz,hg,lift,← eval_pt,first,high_zero A.high_b hz]
  simp

theorem edge_slope (hq : aeval z j.q ≠ 0) (hx : x ∈ locus A c z) :
    (joinPt x.val (evaluate z)).eval (slope A j) = 0 ↔ x ∈ fixedSet A := by
  constructor
  · intro hs
    rw [locus,Set.mem_ofPred_eq,← eval_ne_zero_iff,not_ne_iff,naive_eq A j,
      map_sub,map_mul,map_mul,hs,mul_zero,zero_sub,neg_eq_zero,param_read,
      mul_eq_zero,or_iff_right hq,lift,← eval_pt,first] at hx
    have hb : x.val.support ∉ F.U := fun e =>
      ((x.val.eval_ne_zero_iff _).mpr ((A.unit_b _).mpr e)) hx
    rw [slope_edge j A hb,mul_eq_zero,or_iff_right hq] at hs
    exact ⟨hb,hs⟩
  · rintro ⟨hb,hg⟩
    rw [slope_edge j A hb,hg,mul_zero]

theorem slope_omitted {d : ℚ[X]} (hd : aeval z d ≠ 0)
    (hq : aeval z j.q ≠ 0) (hx : x ∈ locus A c z) :
    (joinPt x.val (evaluate z)).support ∉ openSlope A j d ↔ x ∈ fixedSet A := by
  rw [mem_slope,← eval_ne_zero_iff,param_read,and_iff_right hd,← eval_ne_zero_iff,
    not_ne_iff,edge_slope j hq hx]

theorem near_unit {d : ℚ[X]} (h : d.eval 0 ≠ 0) :
    {z : ℂ | aeval z d ≠ 0} ∈ 𝓝 (0:ℂ) := by
  refine d.continuous_aeval.continuousAt.eventually_ne ?_
  rw [aeval_def,← map_zero (algebraMap ℚ ℂ),eval₂_at_apply]
  simpa using (_root_.map_ne_zero (algebraMap ℚ ℂ)).mpr h

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
