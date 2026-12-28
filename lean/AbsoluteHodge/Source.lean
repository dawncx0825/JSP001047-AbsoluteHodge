module

public import AbsoluteHodge.Statement
public import AbsoluteHodge.Recovery

/-! # Geometric source criterion on the actual cohomology groups

Only the source needs a finite orbit. The Hodge condition at every new
embedding follows from the filtration over the original ground field.
-/
public section
namespace AbsoluteHodge
open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence Groups MumfordTate Cardinal

variable {k : Type} [Field k] [Algebra ℚ k] {Y : SchFT k} {p : ℕ}

local notation "C" => Cell.single Y
local notation "a" => (2 * (p : ℤ))

theorem hodge_of_period [Cell.Frames.PeriodBC]
    {i t : k →ₐ[ℚ] ℂ} {v : Betti C a i} {w : Betti C a t} (hv : Hodge Y p i v)
    {d : (C).HD a}
    (hi : (C).period i.toRingHom a d = twisted C a p i v)
    (ht : (C).period t.toRingHom a d = twisted C a p t w) : Hodge Y p t w := by
  have hd : d ∈ (C).FD a p := by
    apply ((Cell.Frames.PeriodBC.bc C i.toRingHom a).apply_mem_spanMap_iff).mp
    rw [hi]
    exact ((C).F i.toRingHom a p).smul_mem _ hv
  have h := (C).period_mem_F t.toRingHom a hd
  rw [ht] at h
  have h' := ((C).F t.toRingHom a p).smul_mem (((2 * Real.pi * Complex.I) ^ p)⁻¹) h
  unfold twisted at h'
  rw [inv_smul_smul₀ (pow_ne_zero p Complex.two_pi_I_ne_zero)] at h'
  exact h'

/-- One source system over ℚ, and the pullback squares needed for the
particular class. B is restriction to a component followed by pullback,
R records the part seen by the original component, D and E are the
de Rham and étale pullbacks. The inverse Galois element first brings a
source vector to the original component. -/
structure SourceMaps {n m : Type} [Fintype n] [DecidableEq n]
    (X : Sys ⊥ n) (i : k →ₐ[ℚ] ℂ) (v : Betti C a i) where
  u : n → ℚ
  R : Matrix m n ℚ
  B : ∀ t : k →ₐ[ℚ] ℂ, (n → ℚ) →ₗ[ℚ] Betti C a t
  D : (n → k) →ₗ[k] (C).HD a
  E : ∀ l : Nat.Primes, (n → ℚ_[l]) →ₗ[ℚ_[l]] (C).ET l a
  lift : B i u = v
  restrict : ∀ x y, R *ᵥ x = R *ᵥ y → B i x = B i y
  prime : Nat.Primes
  deRham : ∀ x z, X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) x = vecMap (algebraMap ℚ ℂ) z →
    ∀ t : k →ₐ[ℚ] ℂ, (C).period t.toRingHom a (D (vecMap (algebraMap ℚ k) z)) = twisted C a p t (B t x)
  etaleSquare : ∀ (x : n → ℚ) (t : k →ₐ[ℚ] ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ),
    σ.toAlgHom.comp i = t → ∀ l : Nat.Primes,
      etale C a t (B t x) l = twistFactor l p σ.toRingEquiv • E l
        ((X.rhoAdic l (resBot σ.toRingEquiv)⁻¹).val *ᵥ vecMap (algebraMap ℚ ℚ_[l]) x)

structure Source {n m : Type} [Fintype n] [DecidableEq n]
    (X : Sys ⊥ n) (i : k →ₐ[ℚ] ℂ) (v : Betti C a i)
    extends SourceMaps (m := m) (Y := Y) (p := p) X i v where
  finite : (Set.range fun γ =>
    (X.rhoAdic prime γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[prime]) u).Finite
  support : ∀ γ, (X.rhoAdic prime γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[prime]) u ≠
      vecMap (algebraMap ℚ ℚ_[prime]) u →
    R.map (algebraMap ℚ ℚ_[prime]) *ᵥ
      ((X.rhoAdic prime γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[prime]) u) = 0

theorem paired_of_source [IsAlgClosed k] [ArtinKit] [Cell.Frames.PeriodBC]
    (ht : Algebra.trdeg ℚ k < ℵ₀) {n m : Type} [Fintype n] [DecidableEq n]
    {X : Sys ⊥ n} (he : X.Etale) (hc : X.CommonEt) (hb : X.FixedVectorLemma)
    {i : k →ₐ[ℚ] ℂ} {v : Betti C a i} (hv : Hodge Y p i v)
    (S : Source (m := m) (Y := Y) (p := p) X i v) :
    Paired C a p (Hodge Y p) i v := by
  obtain ⟨q,z,hq,hz,hf⟩ := recover_component he hc hb S.prime S.u S.R S.finite S.support
  have hi := (S.restrict _ _ hq).trans S.lift
  have hd := S.deRham _ _ hz
  have hd0 := hd i
  rw [hi] at hd0
  have h0 (l : Nat.Primes) : etale C a i v l =
      S.E l (vecMap (algebraMap ℚ ℚ_[l]) q) := by
    have h := S.etaleSquare q i (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) rfl l
    rw [hi, hf] at h
    have h1 : (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ).toRingEquiv = 1 := rfl
    simpa only [twistFactor, h1, map_one, Units.val_one, PadicInt.coe_one,
      one_pow, one_smul] using h
  refine ⟨S.D (vecMap (algebraMap ℚ k) z), hd0, common_integral_lift C _ a v, ?_⟩
  intro t
  have het (σ : ℂ ≃ₐ[ℚ] ℂ) (e : σ.toAlgHom.comp i = t) (l : Nat.Primes) :
      etale C a t (S.B t q) l = twistFactor l p σ.toRingEquiv • etale C a i v l := by
    rw [S.etaleSquare _ _ σ e, hf, h0]
  refine ⟨S.B t q, ⟨hodge_of_period hv hd0 (hd t), hd t, het⟩, ?_⟩
  intro w hw
  obtain ⟨σ,e⟩ := extend_embedding ht i t
  let l : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply BET_injective C _ a l
  exact (hw.2.2 σ e l).trans (het σ e l).symm

/-- Remaining geometric input for a class of rational realizations. -/
def HasSources (geo : GeoPred) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra ℚ K],
    Algebra.trdeg ℚ K < ℵ₀ →
    ∀ (Z : SchFT K), Smooth Z.π → IsProjective Z.π →
    ∀ (q : ℕ) (t : K →ₐ[ℚ] ℂ) (v : Betti (Cell.single Z) (2 * (q : ℤ)) t),
      Hodge Z q t v →
      ∃ (N M : ℕ) (X : Sys ⊥ (Fin N)), geo ⊥ X ∧
        Nonempty (Source (m := Fin M) (Y := Z) (p := q) X t v)

theorem of_sources [ArtinKit] [Cell.Frames.PeriodBC] {geo : GeoPred}
    (hs : HasSources geo)
    (hi : ∀ {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n),
      geo ⊥ X → X.Etale ∧ X.CommonEt ∧ X.FixedVectorLemma) :
    JSP001047 := by
  intro K _ _ _ _ ht Z hsm hp q t v hv
  obtain ⟨N,M,X,hX,⟨S⟩⟩ := hs K ht Z hsm hp q t v hv
  obtain ⟨he,hc,hb⟩ := hi X hX
  exact paired_of_source ht he hc hb hv S

end AbsoluteHodge
