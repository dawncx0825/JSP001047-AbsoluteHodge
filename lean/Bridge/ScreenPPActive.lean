module
public import Bridge.ScreenPPMatch

/-! Keep a positive uniform active length through the specialization step.
The geometric input supplies a lower bound on the hot level of the chosen grid. -/
@[expose] public noncomputable section

namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology MarkedSystems
open FlagInterpolation

/-- Same function as FlagInterpolation.etaFloor in AssignmentBounds. -/
def floor (b : ℝ) : ℝ := if b < 1 then min 1 ((1 - b)/600) else 1

lemma floor_pos (b : ℝ) : 0 < floor b := by
  unfold floor
  split
  · rename_i h
    exact lt_min one_pos (div_pos (sub_pos.mpr h) (by norm_num))
  · exact one_pos

variable [Digit] [Arena.Facts] {S : Scale ℕ} {k : LogScale S.U}
    {J : Type} {I : J → Type} [∀ j, Finite (I j)] {R : ℕ → J → ℕ → Type}
    {Γ : Type 2} {L : Lineup S k I R Γ}
    {B : Type} {n : B → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    {O : Type*} {Z : Type} {P : ℕ → Leaf Z}
    {C α lo hi : ℝ} {N : ℕ}

/-- The single estimate on the active length used here is the grid bound at β. -/
def Funded (t : Tint S k N) (hi : ℝ) : Prop :=
  algebraMap ℝ _ (2 * Therm.front.width * floor hi) ≤ hot k t.W t.ξ.s

lemma Funded.le {t : Tint S k N} (h : Funded t hi) : floor hi ≤ t.L.ηs := by
  unfold Funded at h
  rw [t.lights.hot_s, (algebraMap_strictMono _).le_iff_le] at h
  exact (mul_le_mul_iff_right₀ (by norm_num [Therm.front, Therm.width] : 0 < 2 * Therm.front.width)).mp h
/-- A realization has a countable exceptional set for the common splitting exponent.
It is chosen before compiling the list and is independent of the measured expressions. -/
def RealizedActive (t : Reading L n) (sees : O → Γ → Prop)
    (x : ∀ i, (∀ m, Pick (P m) i) → ∀ j, Score S (n j)) (N : ℕ) (lo hi : ℝ) : Prop :=
  ∀ o, ∃ bad : Set ℝ, bad.Countable ∧ ∀ β ∈ Set.Ioo lo hi, β ∉ bad →
    ∀ e : ℕ → ℝ, (∀ m, e m ∈ Set.Icc lo hi) → Tendsto e S.U (𝓝 β) →
      ∃ (A : Answer S k N P) (g : Z → Γ), ∀ i,
        sees o (g i) ∧ L.β (g i) = e ∧
        (A.tint i).ξ.s = β ∧ (A.tint i).ξ.a = β ∧
        (A.tint i).table (x i (A.pick i)) = t.table (g i) ∧ Funded (A.tint i) hi

lemma compare_active {sees : O → Γ → Prop} {t : Reading L n}
    {x : ∀ i, (∀ m, Pick (P m) i) → ∀ j, Score S (n j)}
    (tr : S.Trace k) (w : Window α lo hi) (hc : 0 < C)
    (matchLists : Matched L sees C α) (realize : RealizedActive t sees x N lo hi)
    {D : Type} [Finite D] (q : D → Table S n → ℝ) (hq : ∀ d, Measurement (q d)) :
    ∃ A : Answer S k N P,
      WeakTestAgreement False floor lo hi q A (fun i => x i (A.pick i)) := by
  obtain ⟨e,he,converge⟩ := prefix_exponents w.open_lt
  obtain ⟨s,cs,vs,checks⟩ := t.compile_list tr q hq (valid_window w hc) he
  obtain ⟨bound,o,grow,pairs⟩ := matchLists s cs vs
  obtain ⟨bad,hb,good⟩ := realize o
  obtain ⟨β,hβ,safe⟩ := select w.open_lt bad hb
  obtain ⟨ix,within,limit⟩ := converge S.U bound grow β hβ
  obtain ⟨A,g,hg⟩ := good β hβ safe _ (fun m => he (ix m)) limit
  refine ⟨A,⟨β,hβ,fun i => ⟨(hg i).2.2.1,(hg i).2.2.2.1⟩⟩,
    fun i => (hg i).2.2.2.2.2.le,?_,fun h => h.elim⟩
  intro d i j
  rw [(hg i).2.2.2.2.1,(hg j).2.2.2.2.1]
  exact checks _ _ within (hg i).2.1 (hg j).2.1 (pairs _ _ (hg i).1 (hg j).1) d

universe u

theorem full_active_of_matches {u₀ : Ultrafilter ℕ} {H : Hall} (V : ∀ j, Screen H (n j))
    (data : ∀ (Z : Type) [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
      ∀ {τ : Type} [Fintype τ] (v : τ → H.A), Algebra.adjoin H.E (Set.range v) = ⊤ →
        ∃ U ∈ 𝓝 H.zero, ∃ r,
        ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch H Z},
        Scheduled u₀ v α U r S k b →
        ∃ (J : Type) (I : J → Type) (_ : ∀ j, Finite (I j)) (R : ℕ → J → ℕ → Type)
          (Γ : Type 2) (L : Lineup S k I R Γ) (O : Type u) (sees : O → Γ → Prop)
          (t : Reading L n) (C : ℝ), 0 < C ∧ Matched L sees C α ∧
            RealizedActive t sees (fun _ p j => (V j).score S b p) N lo hi) :
    FullAt u₀ False floor V N := by
  intro Z _ _ α lo hi w τ _ v hv
  obtain ⟨U,hU,r,h⟩ := data Z w v hv
  refine ⟨U,hU,r,?_⟩
  intro S k b sch D _ q hq
  obtain ⟨J,I,fi,R,Γ,L,O,sees,t,C,hc,m,hs⟩ := h sch
  exact compare_active sch.scale.tr w hc m hs q hq

end AbsoluteHodge.Bridge.PP
