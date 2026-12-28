module
public import Bridge.TateWeights

/-! A single pair of rank-one generators suffices independently of
dimension, codimension, and the cohomological degree of the dual. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def Generator (W : Hall) (i : ℤ) : Prop :=
  ∃ S : SNC W.A, PureInterior S ∧ Piece S.U 0 (line W 0) ∧ Piece S.U i (line W (-1))

def DualPiece (X : Panel 2 W I) (p : ℕ) : Prop :=
  ∃ (Y : SNC W.A) (q : ℕ) (m : FI) (M : HodgeSystem 2 W m),
    PureInterior Y ∧ Piece Y.U 0 (line W 0) ∧ Piece Y.U (2*(q:ℤ)) M ∧
      (X.toHodgeSystem.tensor (line W p)).dual.SQ (M.tensor (line W q))

variable {Y P T : SNC W.A} {q p a e : ℕ} {M : HodgeSystem 2 W J}
theorem read_row (he : e ≤ p) (big : p+q < a) (t : Ladder T 1 (-1) (2*p))
    (l : Ladder P 2 (-1) a) (u : Piece Y.U 0 (line W 0))
    (m : Piece Y.U (2*(q:ℤ)) M)
    {Z : HodgeSystem 2 W I}
    (s : Z.SQ (((line W 0).sum (M.tensor (line W q))).tensor (line W (-(e:ℤ))))) :
    FactorRow T P P Y a Z := by
  have ht : Piece T.U (2*(e:ℤ)) (line W (-2*e)) := by
    simpa using t.2 (2*e) (by omega)
  have hp : Piece P.U (2*((a:ℤ)-e)) (line W (e-a)) := by
    simpa only [Nat.cast_sub (show e ≤ a by omega),neg_one_mul,neg_sub] using
      l.2 (a-e) (by omega)
  have hq : Piece P.U (2*((a:ℤ)-(e+q))) (line W ((e:ℤ)+q-a)) := by
    simpa only [Nat.cast_sub (show e+q ≤ a by omega),Nat.cast_add,neg_one_mul,neg_sub] using
      l.2 (a-(e+q)) (by omega)
  have h₀ : Piece P.U 0 (line W 0) := by simpa using l.2 0 (Nat.zero_le _)
  refine ⟨2*(e:ℤ),2*((a:ℤ)-e),2*((a:ℤ)-(e+q)),2*(q:ℤ),
    FI.of Unit,FI.of Unit,FI.of Unit,FI.of Unit,FI.of Unit,FI.of Unit,FI.of J,
    line W (-2*e),line W (e-a),line W 0,line W ((e:ℤ)+q-a),line W 0,line W 0,M,
    by omega,by omega,by omega,ht,hp,h₀,hq,h₀,u,m,s.trans (pack_sum M q e a)⟩

theorem product_of_dual {X : Panel 2 W I} (g : Generator W 1) (h : Generator W 2)
    (r : DualPiece X p) : ProductSource X p := by
  obtain ⟨G,dg,ug,tg⟩ := g
  obtain ⟨L,dl,ul,tl⟩ := h
  obtain ⟨Y,q,J,M,dy,u,m,sq⟩ := r
  let a := p+q+1
  obtain ⟨P,l⟩ := build_ladder L 2 (-1) dl ul tl a
  obtain ⟨T,t⟩ := build_ladder G 1 (-1) dg ug tg (2*p)
  have row : (rowPanel X p).toHodgeSystem.SQ ((line W 0).sum (M.tensor (line W q))) := by
    have f : (renumberMap (shiftedDual X p) (rowNumbers I)).toMap.Mono := renumber_mono _ _
    exact f.sq.trans ((HodgeSystem.SQ.refl _).sum sq)
  have big : p+q < a := by omega
  refine ⟨T,P,P,Y,a,by omega,t.1,l.1,l.1,dy,?_,?_⟩
  · apply read_row (le_refl p) big t l u m
    have v : (renumberMap ((rowPanel X p).tensor (Panel.tate 2 W (-(p:ℤ))))
        (Equiv.prodUnique (Option I) Unit)).toMap.Mono := renumber_mono _ _
    exact v.sq.trans (row.tensor (HodgeSystem.SQ.refl _))
  · apply read_row (Nat.zero_le p) big t l u m
    simp only [Nat.cast_zero,neg_zero]
    exact row.trans (append _)

#print axioms read_row
#print axioms product_of_dual
end AbsoluteHodge.Bridge.RankTest.Tate
