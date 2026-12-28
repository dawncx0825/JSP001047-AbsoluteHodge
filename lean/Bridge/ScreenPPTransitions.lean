module
public import Bridge.ScreenPPUnion

/-! Strict subquotients of readings for any family of samples admitting the two constant inputs. These rules apply in particular after specialization. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter Matrix FlagInterpolation
open scoped Alphabet

variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Γ : Type*} {T : Γ → Tint S k N} {P : Palette fun g => (T g).C}

structure Anchors (T : Γ → Tint S k N) (P : Palette fun g => (T g).C) : Prop where
  hot (m : Type) [Finite m] (R : ℕ → Region) [S.Brief R] :
    DigitWindows.PP (fun g => (T g).C) P (fun g => (⊤ : (T g).C.Obj (fun i => CTag m (R i))))
  cold (m : Type) [Finite m] (R : ℕ → Region) [S.Brief R] :
    DigitWindows.PP (fun g => (T g).C) P (fun g => (⊥ : (T g).C.Obj (fun i => CTag m (R i))))

local notation "Zp" => ℤ_[Digit.val]
variable {x : Γ → Score S m} {y : Γ → Score S n}
    {M : ℕ} {A : Γ → ℕ → Matrix n m ℤ} {B : ℕ → Matrix n m Zp}

structure Intertwines (N : ℕ) (x : Γ → Score S m) (y : Γ → Score S n)
    (A : Γ → ℕ → Matrix n m ℤ) (B : ℕ → Matrix n m Zp) (M : ℕ) : Prop where
  src (p) : (x p).pack.Valid N
  dst (p) : (y p).pack.Valid N
  sw (p) : InScale M (x p).wt
  dw (p) : InScale M (y p).wt
  commute (p) : Aligns (A p) B (x p) (y p)

set_option maxHeartbeats 550000 in
theorem Reads.comap (h : Reads T P y) (links : Anchors T P) (pair : Intertwines N x y A B M)
    (hi : ∀ p, (x p).pack.Inj k (T p).ξ (y p).pack (matrixGerm S.U (A p))) :
    Reads T P x := by
  obtain ⟨b,u⟩ := h
  refine ⟨max b (horizon N M),?_⟩
  intro R _ v hv box
  have hp := u R ((le_max_left ..).trans hv) box
  have top := links.hot m R
  apply (hp.forward (fun i => copP (R i) (B i)ᵀ) top).congr
  intro p
  let t := T p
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
theorem Reads.map (h : Reads T P x) (links : Anchors T P) (pair : Intertwines N x y A B M)
    (he : ∀ p, (x p).pack.Onto k (T p).ξ (y p).pack (matrixGerm S.U (A p))) :
    Reads T P y := by
  obtain ⟨b,u⟩ := h
  refine ⟨max b (horizon N M),?_⟩
  intro R _ v hv box
  have hp := u R ((le_max_left ..).trans hv) box
  have bot := links.cold n R
  apply (hp.back (fun i => copP (R i) (B i)ᵀ) bot).congr
  intro p
  let t := T p
  have bound := (le_max_right ..).trans hv
  have wide : Wide t.B N M R := wide_box box (neg_le_neg bound) bound
  change t.C.back _ (t.reading (x p) R) = t.reading (y p) R
  rw [Tint.reading, (pair.commute p).back,Tint.reading]
  congr 1
  apply Subtype.ext
  refine (t.B.back_val Therm.front_lt _ _).trans ?_
  rw [DigitWindows.copZ_dual]
  exact t.lights.onto (A p) (pair.src p) (pair.dst p) (he p) (pair.sw p) (pair.dw p) wide

end AbsoluteHodge.Bridge.PP
