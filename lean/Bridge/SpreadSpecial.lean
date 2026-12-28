module
public import Bridge.Spread
public import Bridge.EtaleBaseChange
public import Geometry.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ehresmann
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along

/-! A single global class is detected on any one fiber reached by parallel
transport. The compactification is smooth projective over the ground field. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Common Plate
open scoped Common.Analytic
open OAI.NumberTheory.Transcendence
variable {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]

theorem asQPAlong_full (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (X : SchFT k) (ht : Smooth X.π) (hq : IsProjective X.π)
    (r : k →+* K) (v : asQP Y hs hp ⟶ (asQP X ht hq).bc r) :
    ∃ (g : Y.X ⟶ X.X) (hg : g ≫ X.π = Y.π ≫ Sp.map r),
      asQPAlong r g hg ht hq hs hp = v := by
  let f := Sch.modelHom (originalModel Y) ((asSch X).bc r).model v.hom
  let g := f.left ≫ (asSch X).bcProj r ≫ (asSchIso X).hom.left
  have hg : g ≫ X.π = Y.π ≫ Sp.map r := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, asSchIso_over, ((asSch X).isPullback_bc r).w,
      ← Category.assoc, Over.w f]
    rfl
  refine ⟨g,hg,QP.hom_ext (Sch.hom_ext ?_)⟩
  intro A _ a y
  apply Over.OverMorphism.ext
  change y.left ≫ (f.left ≫ (asSch X).bcProj r ≫ (asSchIso X).hom.left) =
    (v.hom.app a y).left
  have hf : y.left ≫ f.left = ((asSch X).bc r).probe (v.hom.app a y) :=
    congrArg (·.left) (Sch.modelHom_app (originalModel Y) ((asSch X).bc r).model v.hom a y)
  erw [← Category.assoc, hf, ← Category.assoc, Sch.probe_bc]
  exact congrArg (·.left) (Sch.compareModel_app (asSch X).model (originalModel X)
    (a.comp r) (v.hom.app a y))

theorem compact_spread [CharZero k] (a : k →+* R) (ha : a.Smooth) (Z : QP R) :
    ∃ (X : SchFT k) (hs : Smooth X.π) (hp : IsProjective X.π)
      (D : Boundary (asQP X hs hp)) (f : Z.restrict a ha ⟶ asQP X hs hp),
      D.Complement f := by
  obtain ⟨W,hW,D,u,hu,-⟩ := (Z.restrict a ha).exists_snc
    (fun _ : Unit => (Z.restrict a ha).toTrivial) (fun _ => QP.trivial_proj k)
  let X := asSFT W
  have hs : Smooth X.π := W.smooth
  have hp := asSFT_projective W hW
  let e : W ≅ asQP X hs hp := QP.isoMk (Sch.modelIso W.space.model)
  have sq : QP.PB (𝟙 _) (u ≫ e.hom) u e.inv := by
    refine ⟨congrArg QP.Hom.hom (show 𝟙 _ ≫ u = (u ≫ e.hom) ≫ e.inv by simp),fun h _ => h,fun x y h => ?_⟩
    refine ⟨x,rfl,?_⟩
    change e.hom.hom.app _ (u.hom.app _ x) = y
    rw [h]
    exact congr($(e.inv_hom_id).hom.app _ y)
  exact ⟨X,hs,hp,D.pull e.inv (D.smooth e.inv),u ≫ e.hom,hu.of_pb sq⟩

variable {a : k →+* R} (σ : k →+* ℂ)
    (Z : QP R) (hZ : Z.Proj) {W : QP k} (u : Z ⟶ W.bc a)

/-- A single map to a constant family, evaluated on the actual parameter space. -/
def spread_eval (x : Z.total (Param.spec a σ)) : W.pt σ :=
  (W.space.totalConstant ((Param.spec a σ).pre a) σ (fun b => b.2)
    (u.hom.total (Param.spec a σ) x)).2

theorem spread_eval_continuous : Continuous (spread_eval σ Z u) :=
  continuous_snd.comp ((W.space.totalConstant ((Param.spec a σ).pre a) σ
    (fun b => b.2)).continuous.comp (u.hom.continuous_total _))

theorem spread_motion (x y : (Sch.spec a).pt σ) (p : Path x y)
    (M : Type) [CommRing M] (w : W.B σ M) :
    (hZ.woven.threaded (Param.spec a σ)).motionQ M (.mk p)
      (Sing.bPull ((spread_eval_continuous σ Z u).comp
        (Z.space.continuous_incl (Param.spec a σ) x)) M w) =
      Sing.bPull ((spread_eval_continuous σ Z u).comp
        (Z.space.continuous_incl (Param.spec a σ) y)) M w :=
  (hZ.woven.threaded _).motionQ_project M (spread_eval_continuous σ Z u) _ w

variable (ha : a.Smooth) (f : Z.restrict a ha ⟶ W)

def spreadFiber {r : k →+* K} (j : (Sch.spec a).pt r) : Z.bc j.1 ⟶ W.bc r :=
  Z.fiberRestrict a ha j ≫ f.bc r

theorem spread_eval_fiber {r : k →+* K} (j : (Sch.spec a).pt r) (t : K →+* ℂ)
    (x : (Z.bc j.1).pt t) :
    spread_eval (t.comp r) Z (Z.restrictIncl a ha ≫ f.bc a)
      ⟨(Sch.spec a).map t rfl j,x⟩ =
      (spreadFiber Z ha f j).pt t x := by
  obtain ⟨j,hj⟩ := j
  subst r
  change W.space.map (.id ℂ) rfl (f.hom.app _ _) = _
  rw [Sch.map_id]
  rfl

theorem spread_eval_fiber_B {r : k →+* K} (j : (Sch.spec a).pt r) (t : K →+* ℂ)
    (M : Type) [CommRing M] (w : W.B (t.comp r) M) :
    Sing.bPull ((spread_eval_continuous (t.comp r) Z (Z.restrictIncl a ha ≫ f.bc a)).comp
      (Z.space.continuous_incl (Param.spec a (t.comp r)) ((Sch.spec a).map t rfl j))) M w =
      (spreadFiber Z ha f j).B t M w := by
  exact DFunLike.congr_fun (Sing.bPull_congr _ _ M (spread_eval_fiber Z ha f j t)) w

variable {r : k →+* K} (j : (Sch.spec a).pt r) (t : K →+* ℂ)
    (z : (Sch.spec a).pt (.id k))
    (γ : Path ((Sch.spec a).map t rfl j) ((Sch.spec a).map (t.comp r) rfl z))

/-- The test on a specified class is equivalent on the two fibers. The
same class on the compactification is used on the two sides. -/
theorem special_fiber_test (M : Type) [CommRing M]
    (w : W.B (t.comp r) M) (v : (Z.bc j.1).B t M) :
    (spreadFiber Z ha f j).B t M w = v ↔
    (spreadFiber Z ha f z).B (t.comp r) M w =
      (hZ.woven.threaded (Param.spec a (t.comp r))).motionQ M (.mk γ) v := by
  have h := spread_motion (t.comp r) Z hZ (Z.restrictIncl a ha ≫ f.bc a) _ _ γ M w
  have hj := spread_eval_fiber_B Z ha f j t M w
  have hz := spread_eval_fiber_B Z ha f z (t.comp r) M w
  let m := (hZ.woven.threaded (Param.spec a (t.comp r))).motionQ M (.mk γ)
  have he : m ((spreadFiber Z ha f j).B t M w) = (spreadFiber Z ha f z).B (t.comp r) M w :=
    (congrArg m hj.symm).trans (h.trans hz)
  exact ⟨fun h' => he.symm.trans (congrArg m h'),fun h' =>
    ((hZ.woven.threaded (Param.spec a (t.comp r))).motionQ_bijective M (.mk γ)).injective
      (he.trans h')⟩

end AbsoluteHodge.Bridge
