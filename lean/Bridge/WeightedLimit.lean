module
public import Bridge.WeightedRead
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.LimitFiltration
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm

/-! Weight lowering is automatic on a limit and its invariant subobject. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter
open scoped Topology
open OAI.NumberTheory.Transcendence Groups Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open SchwarzBounds DigitWindows LimitStates HodgeBounds PP
open ArithmeticOrbits
attribute [local instance] binary
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {W : Hall} {X : HodgeSystem 2 W m} {Y : HodgeSystem 2 W n} {A : Matrix n m ℤ}

local notation "cx" => Int.castRingHom ℂ
local notation "dy" => Int.castRingHom ℤ_[2]

local notation "rat" => Int.castRingHom ℚ



variable {w : m → ℤ} {v : n → ℤ} (x : X.Integral) (y : Y.Integral)
    (a : AdaptedWeight (X.fiber W.zero) w) (b : AdaptedWeight (Y.fiber W.zero) v)
    (f : X.Map Y) (e : A.map rat = f.β)


open IteratedPeriods.Monodromy
variable {L : GL m ℤ} {R : GL n ℤ}


open MumfordTate.Spec
variable {M : MHS n} {D : Matrix n n ℂ}

theorem adapted_level (h : AdaptedWeight M v) (i : ℤ) : M.W i = std (-v) (-i) := by
  simpa using h (-i)

theorem adapted_column (h : AdaptedWeight M v) (j : n) : Pi.single j 1 ∈ M.W (v j) := by
  rw [adapted_level h]
  exact single_std.mpr le_rfl

theorem drops_iff (h : AdaptedWeight M v) :
    Drops D v ↔ ∀ i, (M.W i).map D.mulVecLin ≤ M.W (i-2) := by
  constructor
  · intro g i
    rw [adapted_level h,adapted_level h]
    rintro _ ⟨y,hy,rfl⟩
    apply mem_std.mpr
    intro j hj
    change -v j < _ at hj
    rw [mulVecLin_apply,Matrix.mulVec,dotProduct]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases e : D j a = 0
    · rw [e,zero_mul]
    have ha := g j a e
    rw [mem_std.mp hy a (show -v a < -i by omega),mul_zero]
  intro g j i ne
  have hz : D *ᵥ Pi.single i 1 ∈ M.W (v i - 2) := g _ ⟨_,adapted_column h i,rfl⟩
  rw [adapted_level h,mulVec_single_one] at hz
  by_contra! lt
  exact ne (mem_std.mp hz j (show -v j < -(v i - 2) by omega))

theorem lowering_limit {F : ℂ → Filtration n}
    (a : AdaptedWeight M v) (h : Limit 0 (R.val.map cx) F M) : Lowering R v := by
  refine ⟨⟨1,one_pos,by simpa using h.unip⟩,(drops_iff a).mpr ?_⟩
  intro j
  rw [h.weight,h.weight,sub_zero,sub_zero]
  rintro _ ⟨x,hx,rfl⟩
  exact mw_lower hx

include a b f
theorem lowering_sub (h : Lowering R v) (hi : f.Mono)
    (wind : f.β * L.val.map rat = R.val.map rat * f.β) : Lowering L w := by
  obtain ⟨A,c,hc,eq⟩ := system_panel f
  have sq : A * L.val = R.val * A := clear_winding (c • f) eq (by
    change (c • f.β) * _ = _ * (c • f.β)
    rw [Matrix.smul_mul,Matrix.mul_smul,wind])
  have cm : A.map cx * L.val.map cx = R.val.map cx * A.map cx := by
    rw [← Matrix.map_mul,sq,Matrix.map_mul]
  have inj := system_injective (c • f) eq (mono_scale f hc hi)
  have q : IsQuasiUnipotent (L.val.map cx) := by
    obtain ⟨d,u⟩ := h.pure
    exact ⟨d,u.of_injective cm inj⟩
  have hom : (X.fiber W.zero).IsHom (Y.fiber W.zero) (A.map cx) := by
    rw [system_cx (c • f) eq]
    exact (c • f).morph _
  have back := hom.triple.strictW_inj (X.fiber W.zero).opposed (Y.fiber W.zero).opposed inj
  refine ⟨q,(drops_iff a).mpr ?_⟩
  intro i
  rw [← back,← back]
  rintro _ ⟨z,hz,rfl⟩
  change A.map cx *ᵥ (generator L *ᵥ z) ∈ (Y.fiber W.zero).W (i-2)
  rw [Matrix.mulVec_mulVec,generator,logarithm_intertwine q h.pure cm,← Matrix.mulVec_mulVec]
  exact (drops_iff b).mp h.drop i ⟨A.map cx *ᵥ z,hz,rfl⟩

end AbsoluteHodge.Bridge.OrbitFrame
