module
public import Bridge.K1Valid
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Turn

/-! On power series the change of the vertical root is a coefficient
twist. On the zero horizontal slice it is ordinary Laurent rescaling.
At the fixed vertices this rotation acts trivially. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MarkedSystems VolumeComparison Puiseux LaurentSeries
open scoped Alphabet

variable {e : ℕ+}

lemma twist_coeff (e : ℕ+) (n : ℕ) (f : Puiseux Bool qbar) (i : Bool → ℤ) :
    ((HodgeBounds.tint e n) f).coeff i = (tateRoot e ^ n) ^ i false * f.coeff i := by
  rw [HodgeBounds.tint,coeff_twist]
  simp [VolumeComparison.Puiseux.mon,fuse,windUnit]

lemma twist_still (e : ℕ+) (n : ℕ) {f : Puiseux Bool qbar} (h : Silent false f) :
    HodgeBounds.tint e n f = f := by
  ext i
  rw [twist_coeff]
  by_cases hi : f.coeff i = 0
  · rw [hi,mul_zero]
  · rw [h i hi,zpow_zero,one_mul]

lemma twist_constant (e : ℕ+) (n : ℕ) (x : qbar) :
    HodgeBounds.tint e n (HahnSeries.C x) = HahnSeries.C x := by
  apply twist_still
  intro i hi
  by_cases h : i = 0
  · simp [h]
  · simp [HahnSeries.C_apply,h] at hi

lemma twist_curve (e : ℕ+) (n : ℕ) (f : Polynomial qbar) :
    HodgeBounds.tint e n (curve e f) = curve e f := by
  suffices eq : (HodgeBounds.tint e n).comp (curve e) = curve e from DFunLike.congr_fun eq f
  apply Polynomial.ringHom_ext
  · intro x
    simp [curve]
    exact twist_constant e n x
  · rw [RingHom.comp_apply,curve_X]
    ext i
    rw [twist_coeff]
    by_cases hi : i = peg e
    · rw [hi,show peg e false = (e.val : ℤ) from rfl,zpow_natCast,← pow_mul,Nat.mul_comm,
        pow_mul,tateRoot_pow,one_pow,one_mul]
    · simp [w,hi]

lemma twist_iterate (e : ℕ+) (n : ℕ) (f : Puiseux Bool qbar) :
    HodgeBounds.tint e (n+1) f = HodgeBounds.tint e n (HodgeBounds.tint e 1 f) := by
  ext i
  simp only [twist_coeff,pow_succ,mul_zpow,pow_zero,one_mul,mul_assoc]

lemma twist_vein (e : ℕ+) (f : Puiseux Bool qbar) :
    mapHom qbar.val.toRingHom (vein (HodgeBounds.tint e 1 f)) =
    rescale (MarkedSystems.Puiseux.wheelRoot e) (mapHom qbar.val.toRingHom (vein f)) := by
  ext i
  rw [coeff_mapHom,coeff_rescale,coeff_mapHom]
  change qbar.val.toRingHom ((HodgeBounds.tint e 1 f).coeff (fuse 0 i)) = _
  rw [twist_coeff,pow_one,fuse_z,map_mul,map_zpow₀]
  rw [Units.val_zpow_eq_zpow_val,MarkedSystems.Puiseux.coe_wheelRoot]
  have eq : qbar.val.toRingHom (tateRoot e) = MarkedSystems.Puiseux.q (1 / (e.val : ℂ)) := by
    rw [MarkedSystems.Puiseux.q,← mul_div_assoc,mul_one]
    exact coe_tateRoot _
  rw [eq]
  rfl

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {j : B.B}

lemma rotate_reed (r : L.InitialConstraint e j none) :
    ∃ g, (HodgeBounds.tint e 1).comp r.π = (L.F j).push g r.π := by
  let v : L.InitialConstraint e j none := {
    π := (HodgeBounds.tint e 1).comp r.π
    base x := by
      rw [RingHom.comp_apply,r.base]
      exact twist_still e 1 (gx_start x).2
    line := by
      rw [RingHom.comp_apply,r.line,map_add,twist_curve,twist_still e 1 (gx_start _).2]
  }
  obtain ⟨g,hg,_⟩ := r.unique_push v
  exact ⟨g,congrArg Reed.π hg.symm⟩

lemma rotate_other {x : V.A} (r : L.InitialConstraint e j (some x)) (n : ℕ) :
    (HodgeBounds.tint e n).comp r.π = (L.F j).push 1 r.π := by
  rw [Torsor.push_one]
  exact RingHom.ext fun f => twist_still _ _ (r.mute_edge rfl f)

end AbsoluteHodge.Bridge.K1
