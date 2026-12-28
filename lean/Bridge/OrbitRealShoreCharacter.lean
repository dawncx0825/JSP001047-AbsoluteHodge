module
public import Bridge.OrbitRealShoreBase

/-! Even when the projected tangential marking is not the original base marking, every rank-one arithmetic character has its own tangential pullback as limit. -/
@[expose] public noncomputable section
set_option maxHeartbeats 720000
namespace AbsoluteHodge.Bridge.Disk.Shore
open AlgebraicGeometry CategoryTheory Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems Puiseux
open CommAlgCat

variable {H : Hall} {C : Cage H} {T : C.TangentialMarking}
    {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Unique J]

theorem rank_commute (A B : GL J ℚ_[p]) : A * B = B * A := by
  ext i j : 2
  have h : i = default := Subsingleton.elim ..
  have k : j = default := Subsingleton.elim ..
  simp [Matrix.mul_apply,h,k,mul_comm]

theorem scalar_via (R : ArithmeticSystem p H J) {x y x' y' : H.Mark}
    (s : H.loc x' = H.loc x) (t : H.loc y' = H.loc y)
    (e : R.shift x' x s = R.shift y' y t) {σ : ℂ →+* ℂ}
    (h : ∀ i, σ (H.loc x i) = H.loc y i) :
    R.tr x' y' (H.via σ (fun i => by rw [s,t];exact h i)) = R.tr x y (H.via σ h) := by
  have v : (H.dock s).trans (H.via σ h) =
      (H.via σ (x := H.loc x') (y := H.loc y') (fun i => by rw [s,t];exact h i)).trans (H.dock t) := by
    unfold Hall.dock
    rw [← Hall.via_comp,← Hall.via_comp]; rfl
  have q := congrArg (R.tr x' y) v
  rw [R.tr_trans _ x,R.tr_trans _ y',R.tr_dock,R.tr_dock,e,rank_commute] at q
  exact (mul_left_cancel q).symm

def ground (T : C.TangentialMarking) : C(C.sky,H.Mark) := (down C).lift.comp T.onSky

theorem ground_loc (x : C.sky) : H.loc (ground T x) = H.loc (base x) := by
  refine ((down C).loc_lift _).trans ?_
  have a : (down C).toHom = C.baseHom := C.baseHom_anchored.exists_pointed.choose_spec.1
  rw [a]
  exact T.base _ _ x.property

theorem character_reach (T : C.TangentialMarking) (R : ArithmeticSystem p H J) :
    T.Reach (R.pull (down C)) R := by
  constructor
  intro s z hz t w hw σ h g hp
  let x : C.sky := ⟨(s,z),hz⟩
  let y : C.sky := ⟨(t,w),hw⟩
  have := C.simplyConnected_sky T.cusp
  have eq := R.shift_eq (ground T) (⟨base,by unfold base;fun_prop⟩ : C(C.sky,H.Mark))
    (ground_loc (T := T)) x y
  have l : ∀ i, (C.setting s z).float ((down C).ψ i) = HahnSeries.C (H.loc (ground T x) i) := by
    intro i
    rw [ground_loc]
    have a : (down C).toHom = C.baseHom := C.baseHom_anchored.exists_pointed.choose_spec.1
    change (C.setting s z).float ((down C).toHom.ψ i) = _
    rw [a]
    exact C.arc_base _ _ _ _
  let k : ∀ i, σ (H.loc (ground T x) i) = H.loc (ground T y) i :=
    fun i => by rw [ground_loc,ground_loc];exact h i
  have g' : (down C).sendLift (edge T x) (edge T y) g = H.via σ k :=
    base_path (down C).toHom ((down C).loc_lift _).symm ((down C).loc_lift _).symm l k hp
  exact (congrArg (R.tr (ground T x) (ground T y)) g').trans
    (scalar_via R (ground_loc x) (ground_loc y) eq h)

end AbsoluteHodge.Bridge.Disk.Shore
