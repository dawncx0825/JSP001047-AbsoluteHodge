module
public import Bridge.OrbitMinorBasis

/-! Extraction on a fixed-rank subsequence. The group and each subsequent
marking may depend on the index. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitMinor
open Matrix Module Filter Isolate OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
local notation "Z" => ℤ_[2]
local notation "F" => ℚ_[2]
variable {n : Type} [Fintype n] {q : ℕ} [NeZero q] {k : ℕ → ℝ}
    {e : n → ℤ} {φ : ℕ → ℕ}

private theorem quiet_entry (hk : Tendsto k atTop atTop)
    {C : ℕ → Matrix n n ℤ} (hc : SubpowerNormMatrix atTop k C)
    (e : n → ℤ) (j : n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ a : Option n, ‖addMark e (C t) a j‖ ≤ k t ^ ε := by
  apply eventually_all.mpr
  rintro (_|i)
  · exact ((tendsto_rpow_atTop hε).comp hk).eventually (eventually_ge_atTop ‖e j‖)
  · exact hc j i ε hε

theorem from_comb (he : e ≠ 0) {X : ℕ → Set (n → F)}
    (hm : ∀ i, (fun j => (e j : F)) ∈ X i)
    (hk : Tendsto k atTop atTop) (hc : Comb atTop k X)
    (hφ : StrictMono φ) (hr : ∀ i, finrank F (Submodule.span F (X (φ i))) = q) :
    ∃ B : ℕ → Matrix (Fin q) n ℤ, SubpowerNormMatrix atTop (k ∘ φ) B ∧
      ∀ᶠ i in atTop, PacketRows (X (φ i)) e (B i) := by
  classical
  obtain ⟨C,hC,hX⟩ := hc
  let P (i : ℕ) (u : Fin q → Option n) :=
    PacketRows (X (φ i)) e (of (addMark e (C (φ i)) ∘ u))
  have choose_if (i : ℕ) : ∃ u, (∃ s, P i s) → P i u := by
    by_cases h : ∃ s, P i s
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨fun _ => none,fun a => (h a).elim⟩
  choose u hu using choose_if
  refine ⟨fun i => of (addMark e (C (φ i)) ∘ u i),?_,?_⟩
  · intro r j ε hε
    filter_upwards [hφ.tendsto_atTop.eventually (quiet_entry hk hC e j ε hε)] with i hi
    exact hi (u i r)
  · filter_upwards [hφ.tendsto_atTop.eventually hX] with i hi
    exact hu i (complete he (hm _) hi.1 hi.2 (hr i))

variable [DecidableEq n] {G : ℕ → Type*} [∀ i, Group (G i)]

def translated (ρ : ∀ i, G i →* GL n Z) (e : n → ℤ) (i : ℕ) : Set (n → F) :=
  integralVectorOrbit (dualGroup (fieldRep (ρ i)).range) e

theorem translated_span (ρ : ∀ i, G i →* GL n Z) (e : n → ℤ) (i : ℕ) :
    Submodule.span F (translated ρ e i) = fieldSpan (orbit (ρ i) e) := by
  rw [translated,field_orbit];rfl

theorem translated_mark (ρ : ∀ i, G i →* GL n Z) (e : n → ℤ) (i : ℕ) :
    (fun j => (e j : F)) ∈ translated ρ e i :=
  ⟨1,Subgroup.one_mem _,by simp⟩

structure GoodRows {A : Type*} [Group A] (ρ : A →* GL n Z) (e : n → ℤ)
    (B : Matrix (Fin q) n ℤ) : Prop extends
    PacketRows (integralVectorOrbit (dualGroup (fieldRep ρ).range) e) e B where
  home (p : Pivot (orbit ρ e) q) (t : A) :
    ∃ U : Matrix (Fin q) (Fin q) Z,
      B.map (Int.cast : ℤ → Z) = U * (p.T * (ρ t)⁻¹.val)

/-- Only the orbit-vector component of the dual certificate is used. -/
theorem from_cert (ρ : ∀ i, G i →* GL n Z) (he : e ≠ 0)
    (hk : Tendsto k atTop atTop)
    (cert : MatrixCert atTop k (fun i => dualGroup (fieldRep (ρ i)).range))
    (hφ : StrictMono φ) (hr : ∀ i, finrank F (fieldSpan (orbit (ρ (φ i)) e)) = q) :
    ∃ B : ℕ → Matrix (Fin q) n ℤ, SubpowerNormMatrix atTop (k ∘ φ) B ∧
      ∀ᶠ i in atTop, GoodRows (ρ (φ i)) e (B i) := by
  have hb : Bounty atTop k (translated ρ e) :=
    cert.vec (fun _ => e) fun j ε hε =>
      ((tendsto_rpow_atTop hε).comp hk).eventually (eventually_ge_atTop ‖e j‖)
  obtain ⟨B,hB,hgood⟩ := from_comb he (translated_mark ρ e) hk hb.comb hφ
    (q := q) (fun i => by rw [translated_span];exact hr i)
  refine ⟨B,hB,?_⟩
  filter_upwards [hgood] with i hi
  exact ⟨hi,fun p t => p.factor_home _ hi.inner t⟩

/-- Discard a finite initial segment so the first row, full rank and
home factorization hold at every remaining scale. -/
theorem from_cert_tail (ρ : ∀ i, G i →* GL n Z) (he : e ≠ 0)
    (hk : Tendsto k atTop atTop)
    (cert : MatrixCert atTop k (fun i => dualGroup (fieldRep (ρ i)).range))
    (hφ : StrictMono φ) (hr : ∀ i, finrank F (fieldSpan (orbit (ρ (φ i)) e)) = q) :
    ∃ (N : ℕ) (B : ℕ → Matrix (Fin q) n ℤ),
      SubpowerNormMatrix atTop (fun i => k (φ (N+i))) B ∧
      ∀ i, GoodRows (ρ (φ (N+i))) e (B i) := by
  obtain ⟨B,hB,hgood⟩ := from_cert ρ he hk cert hφ hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  have hm : StrictMono (fun i => N + i) := fun _ _ h => Nat.add_lt_add_left h _
  exact ⟨N,fun i => B (N+i),fun a b ε hε => hm.tendsto_atTop.eventually (hB a b ε hε),
    fun i => hN (N+i) (Nat.le_add_right _ _)⟩

end AbsoluteHodge.Bridge.OrbitMinor
