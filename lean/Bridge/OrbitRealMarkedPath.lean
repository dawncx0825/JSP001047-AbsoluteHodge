module
public import Bridge.OrbitRealMarkedParameter

/-! Along an open path of markings, evaluation on both endpoints of
the probe agrees with parallel transport of the entire marked basis. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti Curves
open scoped unitInterval

variable {W : Hall} {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {P : VanPacket X B} {g : C(W.Mark,P.good)} {Y : SchFT W.A}
    (D : Projection P g W.loc Y) {n : ℤ} {s t : W.Mark} (r : Path s t)

abbrev alongProbe (P : VanPacket X B) (g : C(W.Mark,P.good)) (r : Path s t) :=
  P.probe (r.map g.continuous).toContinuousMap

def alongProjection : C(alongProbe P g r,(SFT.anProbe
    ((W.seat.comp W.loc).comp r.toContinuousMap)).obj Y) where
  toFun q := ⟨(D.src ⟨(q.val.1,r q.val.2),q.property⟩,q.val.2),D.square _⟩
  continuous_toFun := by fun_prop

def alongClass (u : (Cell.single Y).probeB ((W.seat.comp W.loc).comp r.toContinuousMap) ℚ n) :
    cohom ℚ (alongProbe P g r) n :=
  pullH ℚ (D.alongProjection r) n
    (Cell.singleS (SFT.anProbe ((W.seat.comp W.loc).comp r.toContinuousMap)) ℚ n Y u)

theorem alongAt (u : (Cell.single Y).probeB ((W.seat.comp W.loc).comp r.toContinuousMap) ℚ n)
    (i : I) {w : W.Mark} (e : r i = w) :
    pullH ℚ (P.atFiber (r.map g.continuous).toContinuousMap i (congrArg g e)) n
      (D.alongClass r u) =
    D.read w (congrArg W.loc e)
      ((Cell.single Y).evB ℚ n ((W.seat.comp W.loc).comp r.toContinuousMap) i rfl u) := by
  subst w
  let f := (W.seat.comp W.loc).comp r.toContinuousMap
  let T := Functor.whiskerLeft (SFT.anOver (Sp W.A)) (SpaceOver.ev f i rfl)
  have h : Cell.singleB (W.seat (W.loc (r i))) ℚ n Y
      ((Cell.single Y).evB ℚ n f i rfl u) =
      pullH ℚ (T.app Y).hom n (Cell.singleS (SFT.anProbe f) ℚ n Y u) :=
    Cell.singleS_natS (SFT.anFunctor (W.seat (W.loc (r i)))) ℚ _ u
  unfold alongClass read
  erw [h,← pullH_comp_apply,← pullH_comp_apply]
  rfl

variable {J : Type} (m : Marking W J (Cell.single Y) n)

theorem alongBasis (j : J) :
    pullH ℚ (P.route (r.map g.continuous)) n (D.read s rfl (m.b s j)) =
      D.read t rfl (m.b t j) := by
  obtain ⟨u,hu⟩ := m.flat r.toContinuousMap j
  have ev (i : I) (w : W.Mark) (e : r i = w) :
      pullH ℚ (P.atFiber (r.map g.continuous).toContinuousMap i (congrArg g e)) n
        (D.alongClass r u) = D.read w rfl (m.b w j) := by
    subst w
    rw [D.alongAt r u i rfl,hu]
    rfl
  rw [← ev 0 s r.source,← ev 1 t r.target]
  exact via_return (r.map g.continuous) (D.alongClass r u)

theorem alongVec [Fintype J] (v : J → ℚ) :
    pullH ℚ (P.route (r.map g.continuous)) n (D.decode m (t := s) rfl v) =
      D.decode m (t := t) rfl v := by
  simp only [decode,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,D.alongBasis r m]

end AbsoluteHodge.Bridge.Disk.Projection
