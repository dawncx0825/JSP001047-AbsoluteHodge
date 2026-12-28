module
public import Bridge.ScreenPPRanges

/-! The final specialization step for a finite family of arithmetic diagrams. -/
@[expose] public noncomputable section

namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology MarkedSystems

variable [Digit] [Arena.Facts] {S : Scale ℕ} {k : LogScale S.U}
    {J : Type} {I : J → Type} [∀ j, Finite (I j)] {R : ℕ → J → ℕ → Type}
    {Γ : Type 2} {L : Lineup S k I R Γ}
    {B : Type} {n : B → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    {O : Type*} {Z : Type} {P : ℕ → Leaf Z}
    {C α lo hi : ℝ} {N : ℕ}

/-- The finite-list part of arithmetic specialization at one fixed geometric radius. -/
def Matched (L : Lineup S k I R Γ) (sees : O → Γ → Prop) (C α : ℝ) : Prop :=
  ∀ {D : Type} [Finite D] (s : D → Shelf I R),
    (∀ d, (s d).fmt.C = C) → (∀ d, (s d).Valid S.U k.height α) →
    ∃ (bound : ℕ → ℕ) (o : O), Tendsto bound S.U atTop ∧
      ∀ g g', sees o g → sees o g' → ∀ d,
        (s d).Agrees S.U L.t.width k.height bound (L.song g) (L.song g')

/-- A realization has a countable exceptional set for the common splitting exponent.
It is chosen before compiling the list and is independent of the measured expressions. -/
def Realized (t : Reading L n) (sees : O → Γ → Prop)
    (x : ∀ i, (∀ m, Pick (P m) i) → ∀ j, Score S (n j)) (N : ℕ) (lo hi : ℝ) : Prop :=
  ∀ o, ∃ bad : Set ℝ, bad.Countable ∧ ∀ β ∈ Set.Ioo lo hi, β ∉ bad →
    ∀ e : ℕ → ℝ, (∀ m, e m ∈ Set.Icc lo hi) → Tendsto e S.U (𝓝 β) →
      ∃ (A : Answer S k N P) (g : Z → Γ), ∀ i,
        sees o (g i) ∧ L.β (g i) = e ∧
        (A.tint i).ξ.s = β ∧ (A.tint i).ξ.a = β ∧
        (A.tint i).table (x i (A.pick i)) = t.table (g i)

lemma compare {sees : O → Γ → Prop} {t : Reading L n}
    {x : ∀ i, (∀ m, Pick (P m) i) → ∀ j, Score S (n j)}
    (tr : S.Trace k) (w : Window α lo hi) (hc : 0 < C)
    (matchLists : Matched L sees C α) (realize : Realized t sees x N lo hi)
    {D : Type} [Finite D] (q : D → Table S n → ℝ) (hq : ∀ d, Measurement (q d)) :
    ∃ A : Answer S k N P,
      WeakTestAgreement False (fun _ => 0) lo hi q A (fun i => x i (A.pick i)) := by
  obtain ⟨e,he,converge⟩ := prefix_exponents w.open_lt
  obtain ⟨s,cs,vs,checks⟩ := t.compile_list tr q hq (valid_window w hc) he
  obtain ⟨bound,o,grow,pairs⟩ := matchLists s cs vs
  obtain ⟨bad,hb,good⟩ := realize o
  obtain ⟨β,hβ,safe⟩ := select w.open_lt bad hb
  obtain ⟨ix,within,limit⟩ := converge S.U bound grow β hβ
  obtain ⟨A,g,hg⟩ := good β hβ safe _ (fun m => he (ix m)) limit
  refine ⟨A,⟨β,hβ,fun i => ⟨(hg i).2.2.1,(hg i).2.2.2.1⟩⟩,
    fun i => (A.tint i).lights.nonneg,?_,fun h => h.elim⟩
  intro d i j
  rw [(hg i).2.2.2.2,(hg j).2.2.2.2]
  exact checks _ _ within (hg i).2.1 (hg j).2.1 (pairs _ _ (hg i).1 (hg j).1) d

universe u

theorem full_of_matches {u₀ : Ultrafilter ℕ} {H : Hall} (V : ∀ j, Screen H (n j))
    (data : ∀ (Z : Type) [Finite Z] [Nonempty Z] {α lo hi : ℝ}, Window α lo hi →
      ∀ {τ : Type} [Fintype τ] (v : τ → H.A), Algebra.adjoin H.E (Set.range v) = ⊤ →
        ∃ U ∈ 𝓝 H.zero, ∃ r,
        ∀ {S : Scale ℕ} {k : LogScale S.U} {b : ℕ → MarkedOrbitBranch H Z},
        Scheduled u₀ v α U r S k b →
        ∃ (J : Type) (I : J → Type) (_ : ∀ j, Finite (I j)) (R : ℕ → J → ℕ → Type)
          (Γ : Type 2) (L : Lineup S k I R Γ) (O : Type u) (sees : O → Γ → Prop)
          (t : Reading L n) (C : ℝ), 0 < C ∧ Matched L sees C α ∧
            Realized t sees (fun _ p j => (V j).score S b p) N lo hi) :
    FullAt u₀ False (fun _ => 0) V N := by
  intro Z _ _ α lo hi w τ _ v hv
  obtain ⟨U,hU,r,h⟩ := data Z w v hv
  refine ⟨U,hU,r,?_⟩
  intro S k b sch D _ q hq
  obtain ⟨J,I,fi,R,Γ,L,O,sees,t,C,hc,m,hs⟩ := h sch
  exact compare sch.scale.tr w hc m hs q hq

end AbsoluteHodge.Bridge.PP
