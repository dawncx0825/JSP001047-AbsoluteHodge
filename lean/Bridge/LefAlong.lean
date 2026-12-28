module
public import Bridge.LefProbe
public import Bridge.PathMeet

/-! The class of the chosen ambient polarization extends over the probe
of every path in the marked sector, by the actual geometric projection. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Betti IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Walk Puiseux
set_option maxHeartbeats 1500000
attribute [local instance] AnRegular.assembled StiffGeometry.assembled

variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x

def fixedMap {z : ℂ} (h : A.Q.C.Good x z) : C(A.moving x z,(F₀).total.pt (F₀).s) :=
  ⟨fun y => ⟨_,A.fiber_through h y⟩,
    (A.through.continuous_pt.comp continuous_subtype_val).subtype_mk _⟩

theorem fixedMap_val {z : ℂ} (h : A.Q.C.Good x z) (y : A.moving x z) :
    (A.fixedMap x h y).val = A.through.pt y.val := rfl

abbrev stripAt := sector (A.Q.C.r (A.Q.H.loc x))

def follow (p : C(↑unitInterval,A.stripAt x)) : C(↑unitInterval,A.Q.C.W.Mark) :=
  A.Q.T.onSky.comp ⟨fun t => ⟨(x,(p t).val),(p t).property⟩,
    (continuous_const.prodMk (continuous_subtype_val.comp p.continuous)).subtype_mk _⟩

def sweepMap (p : C(↑unitInterval,A.stripAt x)) :
    C(track (basepath (A.follow x p)) A.Q.main,(F₀).total.pt (F₀).s) :=
  ⟨fun u => A.fixedMap x (z := (p u.val.2).val) (p u.val.2).property ⟨u.val.1,u.property⟩,by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have e : Continuous fun u : track (basepath (A.follow x p)) A.Q.main => u.val.1 :=
      continuous_fst.comp continuous_subtype_val
    exact A.through.continuous_pt.comp e⟩

abbrev lefSpace (z : ℂ) :=
  cohom ℂ (A.moving x z) M.d →ₗ[ℂ] cohom ℂ (A.moving x z) M.d →ₗ[ℂ] ℂ

abbrev readC (z : ℂ) (v : Fin A.Q.rank → ℚ) :=
  markClass A.Q.m (A.penOver x z) v

variable (ω : cohom ℂ ((A.alongFiber x).total.pt (A.alongFiber x).s) 2) {d : ℕ}

def isLef {z : ℂ} (h : A.Q.C.Good x z) (d : ℕ) (B : A.lefSpace x z) : Prop :=
  (cupOp ℂ (A.moving x z)).LefForm d (pullH ℂ (A.fixedMap x h) 2 ω) M.d B

theorem along_lef (p : C(↑unitInterval,A.stripAt x)) (s t : unitInterval)
    {B : A.lefSpace x (p s).val} {D : A.lefSpace x (p t).val}
    (hB : A.isLef x ω (z := (p s).val) (p s).property d B)
    (hD : A.isLef x ω (z := (p t).val) (p t).property d D)
    (v w : Fin A.Q.rank → ℚ) :
    B (A.readC x (p s).val v) (A.readC x (p s).val w) =
    D (A.readC x (p t).val v) (A.readC x (p t).val w) := by
  have pb := (A.sweep.fibers.cart (Sp.map A.Q.k.ψ)).pb
  have : Smooth A.Q.main.π := MorphismProperty.of_isPullback (P := @Smooth) pb A.sweep.transverse.smooth
  have : IsProjective A.Q.main.π := IsProjective.of_isPullback pb A.sweep.proj
  have := IsProjective.isProper A.Q.main.π
  let q := A.follow x p
  let f := atTime (basepath q) A.Q.main
  have bij := time_bijective (Y := A.Q.main) q
  have fin := MVFinite.finite ℂ ℂ (A.Q.main.mvFinite (basepath q s)) 0
  let θ := pullH ℂ (A.sweepMap x p) 2 ω
  have e (r : unitInterval) : pullH ℂ (f r) 2 θ =
      pullH ℂ (A.fixedMap x (z := (p r).val) (p r).property) 2 ω := by
    unfold θ
    rw [← pullH_comp_apply]
    all_goals rfl
  obtain ⟨u,hu⟩ := lifted A.Q.m q v
  obtain ⟨y,hy⟩ := lifted A.Q.m q w
  have comp := lef_probe (f s) (f t) (bij s) (bij t) θ (B := B) (D := D) (d := d)
    (i := M.d) (by rw [e]; exact hB) (by rw [e]; exact hD) u y
  exact (congrArg₂ (fun a b => B a b) (hu s).symm (hy s).symm).trans
    (comp.trans (congrArg₂ (fun a b => D a b) (hu t) (hy t)))

#print axioms fixedMap
#print axioms along_lef
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
