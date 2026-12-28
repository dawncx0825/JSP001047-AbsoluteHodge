module
public import Bridge.AffineDetect
public import Bridge.AffineColumns
public import Bridge.CuspRelativeMinus

/-! Reduce the two required realizations to one ordinary cohomology
group of a smooth quasi-projective family and a middle-degree affine pencil.
The change from quasi-projective to affine is proved here. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies
open Disk AbsoluteHodge.Bridge.Affine
set_option maxHeartbeats 2000000

variable {W D : Hall} {I J K : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    {X : Panel 2 W I} {p : ℕ} {A : HodgeSystem 2 W J} {B : HodgeSystem 2 W K}

def BothRows (X : Panel 2 W I) (p : ℕ) (A : HodgeSystem 2 W J) : Prop :=
  (raised (rowPanel X p) p).toHodgeSystem.SQ A ∧ (rowPanel X p).toHodgeSystem.SQ A

theorem BothRows.trans (h : BothRows X p A) (k : A.SQ B) : BothRows X p B :=
  ⟨h.1.trans k,h.2.trans k⟩

theorem BothRows.pull (h : BothRows X p A) (f : Pass D W) : BothRows (X.pull f) p (A.pull f) := by
  have ren {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
      (Z : Panel 2 W L) (e : L ≃ M) :
      (renumberPanel Z e).pull f = renumberPanel (Z.pull f) e := rfl
  have r : (rowPanel X p).pull f = rowPanel (X.pull f) p := by
    simp only [rowPanel,ren,shiftedDual,Panel.pull_sum,Panel.pull_dual,Panel.pull_tensor,
      Panel.tate,Panel.pull_powers]
  have a : (raised (rowPanel X p) p).pull f = raised (rowPanel (X.pull f) p) p := by
    simp only [raised,ren,Panel.pull_tensor,Panel.tate,Panel.pull_powers,r]
  unfold BothRows
  rw [← a,← r]
  exact ⟨h.1.pull f,h.2.pull f⟩

abbrev middleTwist (A : HodgeSystem 2 W J) (a : ℕ) :=
  A.tensor (HodgeSystem.tate 2 W a)

def OrdinarySource (X : Panel 2 W I) (p : ℕ) : Prop :=
  ∃ (Z : SchFT W.A) (d a n : ℕ)
    (b : Marking W (Fin n) (Cell.single Z) (2*(a:ℤ))) (A : HodgeSystem 2 W (Fin n)),
    0 < a ∧ Smooth Z.π ∧ IsQuasiProjective Z.π ∧ IsFP Z.π ∧ (∀ z, Z.π.rdim z = d) ∧
    Compatible (Cell.single Z) ∧ b.DefinesRail A ∧ BothRows X p (middleTwist A a)

def MiddleSource (X : Panel 2 W I) (p : ℕ) : Prop :=
  ∃ (Z : SchFT W.A) (a n : ℕ)
    (b : Marking W (Fin n) (Cell.single Z) (2*(a:ℤ))) (A : HodgeSystem 2 W (Fin n)),
    0 < a ∧ Smooth Z.π ∧ IsAffine Z.X ∧ (∀ z, Z.π.rdim z = 2*a) ∧
    Compatible (Cell.single Z) ∧ b.Lattice ∧ b.DefinesRail A ∧
    A.Integral ∧ A.BettiIntegral ∧ BothRows X p (middleTwist A a)

theorem OrdinarySource.cut (h : OrdinarySource X p) :
    ∃ (D : Hall) (f : Pass D W), f.Pointed ∧ Function.Injective D.a ∧
      MiddleSource (X.pull f) p := by
  obtain ⟨Z,d,a,n,b,U,ha,sm,qp,fp,dim,c,m,r⟩ := h
  obtain ⟨S⟩ := pure_over Z (2*a) fp dim
  obtain ⟨l,u,Y,g,lat,rail,j,k,mono,_⟩ := S.detect c m (by omega)
  refine ⟨S.D,S.F,S.pt,S.faithful,S.A,a,l,u,Y,ha,S.smooth,S.affine,S.dim,
    S.good,lat,rail,j,k,(r.pull S.F).trans ?_⟩
  simp only [middleTwist,HodgeSystem.pull_tensor,HodgeSystem.tate,HodgeSystem.pull_powers]
  exact mono.sq.tensor (HodgeSystem.SQ.refl _)

#print axioms BothRows.pull
#print axioms OrdinarySource.cut
end AbsoluteHodge.Bridge.RankTest
