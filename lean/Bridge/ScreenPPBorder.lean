module
public import Bridge.ScreenPPRouting

/-! Read a subspace by strict pullback and a quotient by strict pushforward. The integral matrix may depend on the sample as long as its p-adic counterpart in the reference marking does not. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP.Device
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter Matrix FlagInterpolation
open scoped Alphabet

variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {V : Chapel} {Z : Type} {a : ℕ → Hour V Z} {lo hi C : ℝ}
    {O : Type*} {D : O → ∀ z, Device a k N hi z}

abbrev Rotations (D : O → ∀ z, Device a k N hi z) (lo C : ℝ) :=
  Sigma (staging D lo C).Turn

def Border (x : Rotations D lo C → Score S n) : Prop :=
  ∃ B : ℝ, ∀ R : ℕ → Region, ∀ [S.Brief R] {v : ℝ}, B ≤ v → S.Box R (-v) v →
    (staging D lo C).Pre (fun p => p.1.tint.reading (x p) R)

local notation "Zp" => ℤ_[Digit.val]
variable {x : Rotations D lo C → Score S m} {y : Rotations D lo C → Score S n}
    {M : ℕ} {A : Rotations D lo C → ℕ → Matrix n m ℤ} {B : ℕ → Matrix n m Zp}

structure StrictPair (x : Rotations D lo C → Score S m) (y : Rotations D lo C → Score S n)
    (A : Rotations D lo C → ℕ → Matrix n m ℤ) (B : ℕ → Matrix n m Zp) (M : ℕ) : Prop where
  src (p) : (x p).pack.Valid N
  dst (p) : (y p).pack.Valid N
  sw (p) : InScale M (x p).wt
  dw (p) : InScale M (y p).wt
  commute (p) : Aligns (A p) B (x p) (y p)

set_option maxHeartbeats 550000 in
theorem Border.comap (h : Border y) (pair : StrictPair x y A B M)
    (hi : ∀ p, (x p).pack.Inj k p.1.tint.ξ (y p).pack (matrixGerm S.U (A p))) :
    Border x := by
  obtain ⟨b,u⟩ := h
  refine ⟨max b (horizon N M),?_⟩
  intro R _ v hv box
  have hp := u R ((le_max_left ..).trans hv) box
  have top : (staging D lo C).Pre
      (fun p => (⊤ : ((staging D lo C).turning p).Obj (fun i => CTag m (R i)))) :=
    .base (.hot (Few.tag ..))
  apply (hp.forward (fun i => copP (R i) (B i)ᵀ) top).congr
  intro p
  let t := p.1.tint
  have bound := (le_max_right ..).trans hv
  have wide : Wide t.B N M R := wide_box box (neg_le_neg bound) bound
  change t.C.forward _ (t.reading (y p) R) = t.reading (x p) R
  rw [Tint.reading, (pair.commute p).forward,Tint.reading]
  congr 1
  apply Subtype.ext
  refine (t.B.forward_val Therm.front_lt _ _).trans ?_
  rw [DigitWindows.copZ_dual]
  exact t.lights.inj (A p) (pair.src p) (pair.dst p) (hi p) (pair.sw p) (pair.dw p) wide

set_option maxHeartbeats 550000 in
theorem Border.map (h : Border x) (pair : StrictPair x y A B M)
    (he : ∀ p, (x p).pack.Onto k p.1.tint.ξ (y p).pack (matrixGerm S.U (A p))) :
    Border y := by
  obtain ⟨b,u⟩ := h
  refine ⟨max b (horizon N M),?_⟩
  intro R _ v hv box
  have hp := u R ((le_max_left ..).trans hv) box
  have bot : (staging D lo C).Pre
      (fun p => (⊥ : ((staging D lo C).turning p).Obj (fun i => CTag n (R i)))) :=
    .base (.cold (Few.tag ..))
  apply (hp.back (fun i => copP (R i) (B i)ᵀ) bot).congr
  intro p
  let t := p.1.tint
  have bound := (le_max_right ..).trans hv
  have wide : Wide t.B N M R := wide_box box (neg_le_neg bound) bound
  change t.C.back _ (t.reading (x p) R) = t.reading (y p) R
  rw [Tint.reading, (pair.commute p).back,Tint.reading]
  congr 1
  apply Subtype.ext
  refine (t.B.back_val Therm.front_lt _ _).trans ?_
  rw [DigitWindows.copZ_dual]
  exact t.lights.onto (A p) (pair.src p) (pair.dst p) (he p) (pair.sw p) (pair.dw p) wide

end AbsoluteHodge.Bridge.PP.Device
