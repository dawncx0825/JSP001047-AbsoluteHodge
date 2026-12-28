module
public import Bridge.LefAlong

/-! In marked coordinates, the Lefschetz form is independent of the
nearby point throughout the good sector. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Walk Puiseux
set_option maxHeartbeats 1500000

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
    (ω : cohom ℂ ((A.alongFiber x).total.pt (A.alongFiber x).s) 2)
    {d : ℕ} {z w : ℂ}

theorem same_lef (hz : A.Q.C.Good x z) (hw : A.Q.C.Good x w)
    {B : A.lefSpace x z} {D : A.lefSpace x w}
    (hB : A.isLef x ω hz d B) (hD : A.isLef x ω hw d D)
    (u v : Fin A.Q.rank → ℚ) :
    B (A.readC x z u) (A.readC x z v) = D (A.readC x w u) (A.readC x w v) := by
  have := sector_simplyConnected (A.Q.C.r_pos A.Q.cusp (A.Q.H.loc x))
  let p := PathConnectedSpace.somePath (⟨z,hz⟩ : A.stripAt x) (⟨w,hw⟩ : A.stripAt x)
  have step (s t : A.stripAt x) (e : p 0 = s) (k : p 1 = t)
      {C : A.lefSpace x s.val} {F : A.lefSpace x t.val}
      (hc : A.isLef x ω (z := s.val) s.property d C) (hf : A.isLef x ω (z := t.val) t.property d F) :
      C (A.readC x s.val u) (A.readC x s.val v) = F (A.readC x t.val u) (A.readC x t.val v) := by
    subst s
    subst t
    exact A.along_lef x ω p.toContinuousMap 0 1 hc hf u v
  exact step _ _ p.source p.target hB hD

theorem lef_matrix (hz : A.Q.C.Good x z) {B : A.lefSpace x z} (hB : A.isLef x ω hz d B) :
    ∃ L : Matrix (Fin A.Q.rank) (Fin A.Q.rank) ℂ,
      ∀ {w : ℂ} (hw : A.Q.C.Good x w) {D : A.lefSpace x w}, A.isLef x ω hw d D →
      ∀ j k, D (A.readC x w (Pi.single j 1)) (A.readC x w (Pi.single k 1)) = L j k := by
  refine ⟨Matrix.of fun j k =>
    B (A.readC x z (Pi.single j 1)) (A.readC x z (Pi.single k 1)),?_⟩
  intro w hw D hD j k
  exact A.same_lef x ω hw hz hD hB _ _

#print axioms same_lef
#print axioms lef_matrix
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
