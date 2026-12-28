module
public import Bridge.OrbitRealProjection

/-! Probe cohomology of the algebraic family restricts to ordinary
cohomology of each fiber of the topological pencil, including both
ends on a non-closed lift of a loop. -/
@[expose] public noncomputable section
set_option maxHeartbeats 600000
namespace AbsoluteHodge.Bridge.Disk.Projection
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence MumfordTate.M PeriodBounds.MarkedSystems
open PeriodBounds.GeometricFamilies Betti Curves
open scoped unitInterval

variable {W : Hall} {X B S : Type} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] {P : VanPacket X B} {g : C(S,P.good)}
    {l : C(S,W.Pt)} {Y : SchFT W.A}
    (D : Projection P g l Y) {n : ℤ}

theorem read_as (s : S) {x : W.Pt} (e : x = l s)
    (u : (Cell.single Y).HB (W.seat x) ℚ n)
    (d : C(P.Y (g s),Y.pt (W.seat x)))
    (hd : ∀ z, (d z).val = (D.atPoint s z).val) :
    D.read s e u = pullH ℚ d n (Cell.singleB (W.seat x) ℚ n Y u) := by
  subst x
  have eq : d = D.atPoint s := ContinuousMap.ext fun z => Subtype.ext (hd z)
  subst d
  rfl

variable {t : S} (r : Path t t)
    (a : C(↑I,W.Mark)) (ha : ∀ i, W.loc (a i) = l (r i))

theorem readPath_at (u : (Cell.single Y).probeB ((W.seat.comp W.loc).comp a) ℚ n)
    (i : I) {s : S} (e : r i = s) :
    pullH ℚ (P.atFiber (r.map g.continuous).toContinuousMap i (congrArg g e)) n
      (D.readPath r a ha u) =
    D.read s ((ha i).trans (congrArg l e))
      ((Cell.single Y).evB ℚ n ((W.seat.comp W.loc).comp a) i rfl u) := by
  subst s
  let d : C(P.Y (g (r i)), Y.pt (W.seat (W.loc (a i)))) :=
    ⟨fun z => ⟨(D.atPoint _ z).val,(D.atPoint _ z).property.trans
      (congrArg W.seat (ha i)).symm⟩,
      (continuous_subtype_val.comp (D.atPoint _).continuous).subtype_mk _⟩
  rw [D.read_as _ _ _ d (fun _ => rfl)]
  let f := (W.seat.comp W.loc).comp a
  let T := Functor.whiskerLeft (SFT.anOver (Sp W.A)) (SpaceOver.ev f i rfl)
  have h : Cell.singleB (W.seat (W.loc (a i))) ℚ n Y
      ((Cell.single Y).evB ℚ n f i rfl u) =
      pullH ℚ (T.app Y).hom n (Cell.singleS (SFT.anProbe f) ℚ n Y u) :=
    Cell.singleS_natS (SFT.anFunctor (W.seat (W.loc (a i)))) ℚ _ u
  unfold readPath
  erw [h,← pullH_comp_apply,← pullH_comp_apply]
  rfl

end AbsoluteHodge.Bridge.Disk.Projection
