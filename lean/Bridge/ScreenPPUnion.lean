module
public import Bridge.ScreenPPBorder

/-! Pass a transverse intersection or sum through the common change of marking. The expression shares one width threshold across the two inputs. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter Matrix FlagInterpolation
open scoped Alphabet
variable [Digit] [FullBand.Core] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Γ : Type*}

def Reads (T : Γ → Tint S k N) (P : Palette fun g => (T g).C) (x : Γ → Score S m) : Prop :=
  ∃ B : ℝ, ∀ R : ℕ → Region, ∀ [S.Brief R] {v : ℝ}, B ≤ v → S.Box R (-v) v →
    DigitWindows.PP (fun g => (T g).C) P (fun g => (T g).reading (x g) R)

variable {T : Γ → Tint S k N} {P : Palette fun g => (T g).C}
    {x y z : Γ → Score S m} {M : ℕ}

structure Clean (T : Γ → Tint S k N) (x y : Γ → Score S m) (M : ℕ) : Prop where
  left (g) : (x g).pack.Valid N
  right (g) : (y g).pack.Valid N
  weight (g) : (x g).wt = (y g).wt
  small (g) : InScale M (x g).wt
  same (g) : (x g).g = (y g).g
  joint (g r) : Joint k (T g).ξ r (x g).wt ((x g).pack.flag r) ((y g).pack.flag r)

set_option maxHeartbeats 600000 in
lemma Reads.meet (hx : Reads T P x) (hy : Reads T P y) (h : Clean T x y M)
    (hz : ∀ g, (z g).pack = (x g).pack.low (y g).pack) (e : ∀ g, (z g).g = (x g).g) :
    Reads T P z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨max (max a b) (horizon N M),?_⟩
  intro R _ v hv box
  obtain ⟨hab,hw⟩ := max_le_iff.mp hv
  obtain ⟨hl,hr⟩ := max_le_iff.mp hab
  apply ((ha R hl box).inf (hb R hr box)).congr
  intro g
  let t := T g
  have wide : Wide t.B N M R := wide_box box (neg_le_neg hw) hw
  simp only [Tint.reading,hz,e,h.same,LabelOperators.run_eq_forward,← LabelOperators.forward_inf]
  congr 1
  apply Subtype.ext
  refine (t.B.inf_val Therm.front_lt _ _).trans ?_
  exact t.lights.meet_obj (h.left g) (h.right g) (h.weight g) (h.joint g) (h.small g) wide

set_option maxHeartbeats 600000 in
lemma Reads.join (hx : Reads T P x) (hy : Reads T P y) (h : Clean T x y M)
    (hz : ∀ g, (z g).pack = (x g).pack.high (y g).pack) (e : ∀ g, (z g).g = (x g).g) :
    Reads T P z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨max (max a b) (horizon N M),?_⟩
  intro R _ v hv box
  obtain ⟨hab,hw⟩ := max_le_iff.mp hv
  obtain ⟨hl,hr⟩ := max_le_iff.mp hab
  apply ((ha R hl box).sup (hb R hr box)).congr
  intro g
  let t := T g
  have wide : Wide t.B N M R := wide_box box (neg_le_neg hw) hw
  simp only [Tint.reading,hz,e,h.same,run_back,← LabelOperators.back_sup]
  congr 1
  apply Subtype.ext
  refine (t.B.sup_val Therm.front_lt _ _).trans ?_
  exact t.lights.join_obj (h.left g) (h.right g) (h.weight g) (h.joint g) (h.small g) wide

end AbsoluteHodge.Bridge.PP
