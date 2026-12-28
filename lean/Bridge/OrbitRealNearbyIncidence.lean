module
public import Bridge.OrbitRealTaylor
import all OAI.NumberTheory.Transcendence.MumfordTate.M.FamArc

/-! Evaluating the denominator-cleared equation detects precisely the
points of the moving fiber projected to the compact ambient. -/
@[expose] public noncomputable section
set_option maxHeartbeats 700000
namespace AbsoluteHodge.Bridge.Disk.Ambient.Centered
open AlgebraicGeometry CategoryTheory Limits Set Polynomial Scheme.Hom Scheme.pt
open OAI.NumberTheory.Transcendence MumfordTate.M Cultivation Betti

variable {F : Farm} {σ : Type} [Fintype σ] {A : Trial F σ} (D : Centered A)

def joinPt {S T : Scheme.{0}} (x : S.pt ℂ) (y : T.pt ℂ) :=
  (Scheme.pt.prodHomeomorph S T).symm (x,y)

theorem first {S T : Scheme.{0}} (x : S.pt ℂ) (y : T.pt ℂ) :
    (prod.fst : S ⨯ T ⟶ _).pt (joinPt x y) = x :=
  congrArg Prod.fst ((Scheme.pt.prodHomeomorph S T).apply_symm_apply (x,y))

theorem second {S T : Scheme.{0}} (x : S.pt ℂ) (y : T.pt ℂ) :
    (prod.snd : S ⨯ T ⟶ _).pt (joinPt x y) = y :=
  congrArg Prod.snd ((Scheme.pt.prodHomeomorph S T).apply_symm_apply (x,y))

theorem matching_eval (A : Trial F σ) (x : F.X.X.pt ℂ) {w : ℂ} (c : Bubble σ)
    {y : (P σ).pt ℂ} (e : P.coordinates σ y = c.val w) (ne : aeval w c.Q ≠ 0) :
    (joinPt x (evaluate w)).eval (naive A c) =
      aeval w c.Q * (joinPt x y).eval (A.toSeed.equation prod.fst prod.snd P.s (P.t σ)) := by
  have h (p : ℚ[X]) : (joinPt x (evaluate w)).eval (param F p) = aeval w p := by
    rw [param,eval_spCoord,second,evaluate,Sp.toRingHom_pt]
    rfl
  change (joinPt x (evaluate w)).eval
    (A.toSeed.eqn prod.fst (param F c.Q) (fun j => param F (c.P j)) (param F c.R)) = _
  simp only [Seed.eqn,Seed.equation,one_mul,map_sub,map_add,map_mul,map_sum,h,
    ← eval_pt,first,second,← P.coordinates_s,← P.coordinates_t,e,Bubble.val]
  rw [mul_sub,mul_add,Finset.mul_sum]
  simp only [← mul_assoc,mul_div_cancel₀ _ ne]

variable [Analytic.Connectivity] [AnalyticMoves] {c : Bubble σ}

abbrev pick {z : ℂ} (h : z ∈ c.safe D.good) : D.family.good := ⟨_,h.2⟩

theorem hit {z : ℂ} (h : z ∈ c.safe D.good) (x : D.family.Y (D.pick h)) :
    ¬IsUnit (naive A c (joinPt (D.family.p.an ratCx x.val).val (evaluate z)).support) := by
  rw [← eval_ne_zero_iff,not_ne_iff]
  have e : P.coordinates σ (A.f.pt x.val.val) = c.val z := x.property
  change (joinPt (A.p.pt x.val.val) (evaluate z)).eval (naive A c) = 0
  rw [matching_eval A _ c e h.1]
  have he : joinPt (A.p.pt x.val.val) (A.f.pt x.val.val) =
      (prod.lift A.p A.f).pt x.val.val := by
    apply (Scheme.pt.prodHomeomorph _ _).injective
    rw [joinPt,Homeomorph.apply_symm_apply]
    change (_,_) = (Scheme.Hom.pt prod.fst _,Scheme.Hom.pt prod.snd _)
    erw [← pt_comp _ prod.fst,← pt_comp _ prod.snd,prod.lift_fst,prod.lift_snd]
  erw [he,A.equation.eval_zero,mul_zero]

end AbsoluteHodge.Bridge.Disk.Ambient.Centered
