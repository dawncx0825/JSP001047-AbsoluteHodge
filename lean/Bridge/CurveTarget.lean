module
public import Bridge.HodgeAlong
public import Bridge.CurveSpread
public import Bridge.CurveInvariantFinite
public import Bridge.BasicTransfer
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar

/-! A finite orbit of the given marked class suffices at each generic curve
step. The rational invariant-cycle lift is corrected before descending again. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory Cardinal
open OAI.NumberTheory.BirchSwinnertonDyer.BSD Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence Groups MumfordTate Cell
attribute [local instance 2000] IntermediateField.algebra'

theorem rational_to_hodge [ArchTheory] [HodgePolar]
    {k K : Type} [Field k] [Field K] [Algebra ℚ k] [Algebra ℚ K]
    {Y : SchFT K} {X : SchFT k} (hs : Smooth X.π) (hp : IsProjective X.π)
    {u : k →ₐ[ℚ] K} (g : Cell.Along (Cell.single Y) (Cell.single X) (Sp.map u.toRingHom))
    (p : ℕ) (i : K →ₐ[ℚ] ℂ)
    (x : Betti (Cell.single X) (2*(p:ℤ)) (i.comp u)) (hx : Hodge Y p i (restrictB g p i x)) :
    ∃ w : Betti (Cell.single X) (2*(p:ℤ)) (i.comp u), Hodge X p (i.comp u) w ∧
      restrictB g p i w = restrictB g p i x := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : ArtinKit := ArtinKit.assembled
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  obtain ⟨m,⟨a⟩⟩ := Cell.Frames.Existence.assemblyStep.fin (Cell.single X) (i.comp u).toRingHom (2*(p:ℤ))
  obtain ⟨n,⟨b⟩⟩ := Cell.Frames.Existence.assemblyStep.fin (Cell.single Y) i.toRingHom (2*(p:ℤ))
  exact lift_hodge_along g p i a b
    ((HodgePolar.polarizes (i.comp u).toRingHom).polarizable X (2*(p:ℤ)) a.b) x hx

def MarkedCurveOrbits : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℚ K]
    (k : IntermediateField ℚ K) [IsAlgClosed k],
    Algebra.trdeg ℚ k < ℵ₀ → Algebra.trdeg k K = 1 →
    ∀ (R : Type) [CommRing R] [IsDomain R] (a : (↥k) →+* R) [(Sch.spec a).IsAffineCurve],
    a.Smooth → ∀ (j : (Sch.spec a).pt k.val.toRingHom), Function.Injective j.1 →
    ∀ (Z : QP R) (hZ : Z.Proj) (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
      (e : Z.bc j.1 ≅ asQP Y hs hp) (i : K →ₐ[ℚ] ℂ) (p : ℕ)
      (v : Betti (Cell.single Y) (2*(p:ℤ)) i), Hodge Y p i v →
    FiniteCurveOrbit hZ j i.toRingHom (2*(p:ℤ)) (curveMark (r := k.val) j e i p v)

theorem hasLifts_of_finite [ArchTheory] [HodgePolar] (ho : MarkedCurveOrbits) : HasLifts := by
  apply hasLifts_of_curves
  intro K _ _ _ _ k _ h hd Y hs hp p i v hv
  obtain ⟨R,_,_,a,hc,ha,j,hj,Z,hZ,⟨e⟩⟩ := curve_spread (↥k) hd Y hs hp
  obtain ⟨X,hX,hP,g,hg,w,rfl⟩ := curve_finite_lift hZ ha (r := k.val) j e i p v
    (ho K k h hd R a ha j hj Z hZ Y hs hp e i p v hv)
  exact ⟨X,hX,hP,g,hg,rational_to_hodge hX hP (u := k.val) (Cell.Along.single _ g hg) p i w hv⟩

theorem curve_target [ArchTheory] [HodgePolar] (pp : Deep.PP) [pp.Basic]
    (hm : M.Measures (Geometric pp) tateSys B.BAppend) (ho : MarkedCurveOrbits) :
    JSP001047 := basic_target pp hm (hasLifts_of_finite ho)

end AbsoluteHodge.Bridge
