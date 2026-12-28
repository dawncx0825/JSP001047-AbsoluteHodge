module
public import Bridge.WeightedDiagonal
public import Bridge.WeightedTransfer
public import Bridge.OrbitRealRows
public import Bridge.ScreenPanel
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-! Clear the rational Betti map simultaneously over ℂ and at two. -/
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


def weightScreen (X : HodgeSystem 2 W m) (x : X.Integral) (w : m → ℤ) : Screen W m where
  wt := w
  F s := (X.fiber s).F
  G s := (X.fiber s).F
  ρ := x.onAnchorZ

theorem Moves.system (h : Y.Horizontal) : Moves (fun s => (Y.fiber s).F) := by
  intro m g x hg _
  obtain ⟨a,ha⟩ := (Y.fiber (g x)).opposed.topF
  obtain ⟨b,hb⟩ := (Y.fiber (g x)).opposed.botF
  have anti := (Y.fiber (g x)).opposed.antiF
  have hf : Fits (a.natAbs + b.natAbs) (Y.fiber (g x)).F :=
    ⟨anti,top_unique (ha ▸ anti (show -((a.natAbs + b.natAbs : ℕ):ℤ) ≤ a by omega)),
      bot_unique (hb ▸ anti (show b ≤ ((a.natAbs + b.natAbs : ℕ):ℤ) + 1 by omega))⟩
  apply motion_of_lifts (F := fun y => (Y.fiber (g y)).F) (x := x) hf (fun y => (Y.fiber (g y)).opposed.antiF)
    (fun y i => h.rank_F (g y) (g x) i)
  intro i v hv
  obtain ⟨s,hs,he,_⟩ := (h g x hg.cont hg.hol).lift i v hv
  exact ⟨s,hs.hol,hs.mem,he⟩

theorem system_panel (f : X.Map Y) :
    ∃ (A : Matrix n m ℤ) (d : ℚ), d ≠ 0 ∧ A.map rat = (d • f).β := by
  obtain ⟨w,d,hd,h⟩ := clear_row (fun p : n × m => f.β p.1 p.2)
  refine ⟨Matrix.of (fun i j => w (i,j)),d,hd,?_⟩
  ext i j
  exact h (i,j)

theorem system_action (f : X.Map Y) (e : A.map rat = f.β)
    (x : X.toArithmeticSystem.Integral) (y : Y.toArithmeticSystem.Integral)
    (g : W.Anchor) :
    A.map dy * (x.onAnchorZ g).val = (y.onAnchorZ g).val * A.map dy := by
  let φ := algebraMap ℤ_[2] ℚ_[2]
  have L : (A.map dy).map φ = f.β.map (algebraMap ℚ ℚ_[2]) := by
    rw [← e]
    ext i j; simp [φ]
  apply Matrix.map_injective (show Function.Injective φ from fun a b eq => Subtype.ext eq)
  dsimp only
  rw [Matrix.map_mul,Matrix.map_mul,L]
  change _ * (GeneralLinearGroup.map φ (x.onAnchorZ g)).val =
    (GeneralLinearGroup.map φ (y.onAnchorZ g)).val * _
  unfold φ
  rw [x.up_onAnchorZ,y.up_onAnchorZ]
  exact (f.ar W.zero W.zero g).symm

theorem system_cx (f : X.Map Y) (e : A.map rat = f.β) :
    A.map cx = f.β.map (algebraMap ℚ ℂ) := by
  rw [← e]
  ext i j; simp

theorem system_injective (f : X.Map Y) (e : A.map rat = f.β)
    (h : f.Mono) : Function.Injective (A.map cx).mulVec := by
  rw [system_cx f e]
  obtain ⟨B,hB⟩ := minj_iff_leftInverse.mp h
  apply minj_of_leftInverse (C := B.map (algebraMap ℚ ℂ))
  rw [← Matrix.map_mul,hB,Matrix.map_one] <;> simp

theorem system_surjective (f : X.Map Y) (e : A.map rat = f.β)
    (h : f.Epi) : Function.Surjective (A.map cx).mulVec := by
  rw [system_cx f e]
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  apply msurj_of_rightInverse (C := B.map (algebraMap ℚ ℂ))
  rw [← Matrix.map_mul,hB,Matrix.map_one] <;> simp


theorem weight_fit (x : X.Integral) (w : m → ℤ) (hx : X.Horizontal) :
    ∀ᶠ N in atTop, (weightScreen X x w).Fits N := by
  obtain ⟨a,ha⟩ := (X.fiber W.zero).opposed.topF
  obtain ⟨b,hb⟩ := (X.fiber W.zero).opposed.botF
  refine (eventually_ge_atTop (a.natAbs + b.natAbs)).mono ?_
  intro N hn
  refine Eventually.of_forall fun s => ?_
  have ht : (X.fiber s).F a = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hx.rank_F s W.zero,ha,finrank_top]
  have hl : (X.fiber s).F b = ⊥ := by
    rw [← Submodule.finrank_eq_zero,hx.rank_F s W.zero,Submodule.finrank_eq_zero,hb]
  have ant := (X.fiber s).opposed.antiF
  have fit : Fits N (X.fiber s).F :=
    ⟨ant,top_unique (ht ▸ ant (show -(N:ℤ) ≤ a by omega)),
      bot_unique (hl ▸ ant (show b ≤ (N:ℤ)+1 by omega))⟩
  exact ⟨fit,fit⟩

end AbsoluteHodge.Bridge.OrbitFrame
