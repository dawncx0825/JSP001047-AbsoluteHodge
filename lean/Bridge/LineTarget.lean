module
public import Bridge.CurveTarget
public import Bridge.CurveLine
public import Bridge.CurveInvariantOrbit

/-! Keep the given rational class in the Hodge filtration at the end of
each loop on a finite étale cover of a basic open in the line. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence Groups MumfordTate Cell
attribute [local instance 2000] IntermediateField.algebra'

open OAI.NumberTheory.BirchSwinnertonDyer Sing ExtQ

def HodgeReturns {R : Type} [CommRing R] {X : QP R} {k K : Type} [Field k] [Field K]
    {b : k →+* R} {r : k →+* K} (j : (Sch.spec b).pt r) (t : K →+* ℂ)
    (p : ℕ) (v : ((X.bc j.1).B t ℚ).slice (2*(p:ℤ))) (h : X.Proj)
    : Prop := ∀ γ : PathQ ((Sch.spec b).map t rfl j) ((Sch.spec b).map t rfl j),
      (inflateN _ ℂ (2*(p:ℤ)) (emb ℂ
        (((h.woven.threaded (Param.spec b (t.comp r))).motionQ ℚ γ).slice (2*(p:ℤ)) v))).val ∈
          ((X.bc j.1).MH t).F p

def MarkedLineReturns : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℚ K]
    (k : IntermediateField ℚ K) [IsAlgClosed k],
    Algebra.trdeg ℚ k < ℵ₀ → Algebra.trdeg k K = 1 →
    ∀ (R : Type) [CommRing R] [IsDomain R] (a : (↥k) →+* R) [(Sch.spec a).IsAffineCurve],
    a.Smooth → OverLine (↥k) a → ∀ (j : (Sch.spec a).pt k.val.toRingHom), Function.Injective j.1 →
    ∀ (Z : QP R) (hZ : Z.Proj) (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
      (e : Z.bc j.1 ≅ asQP Y hs hp) (i : K →ₐ[ℚ] ℂ) (p : ℕ)
      (v : Betti (Cell.single Y) (2*(p:ℤ)) i), Hodge Y p i v →
    HodgeReturns j i.toRingHom p (curveMark (r := k.val) j e i p v) hZ

theorem hasLifts_of_returns [ArchTheory] [HodgePolar] (ho : MarkedLineReturns) : HasLifts := by
  apply hasLifts_of_curves
  intro K _ _ _ _ k _ h hd Y hs hp p i v hv
  obtain ⟨R,_,_,a,hc,ha,j,hj,hl,Z,hZ,⟨e⟩⟩ := line_spread (↥k) hd Y hs hp
  obtain ⟨X,hX,hP,g,hg,w,rfl⟩ := curve_finite_lift hZ ha (r := k.val) j e i p v
    (finite_curve_orbit_of_hodge j i.toRingHom p _ hZ
      (ho K k h hd R a ha hl j hj Z hZ Y hs hp e i p v hv))
  exact ⟨X,hX,hP,g,hg,rational_to_hodge hX hP (u := k.val) (Cell.Along.single _ g hg) p i w hv⟩

theorem line_target [ArchTheory] [HodgePolar] (pp : Deep.PP) [pp.Basic]
    (hm : M.Measures (Geometric pp) tateSys B.BAppend) (ho : MarkedLineReturns) :
    JSP001047 := basic_target pp hm (hasLifts_of_returns ho)

end AbsoluteHodge.Bridge
