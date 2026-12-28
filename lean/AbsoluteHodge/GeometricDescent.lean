module

public import AbsoluteHodge.Realizations
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period

/-! # The descent argument on the geometric cohomology groups

Fix a ground field and a cell. The geometric étale group is the same for
all embeddings. Write its Tate twist in the roots-of-unity frame given
by the first embedding. The positive cyclotomic power occurs on the right.
-/

@[expose] public section
noncomputable section

namespace AbsoluteHodge
open AlgebraicGeometry OAI.NumberTheory.Transcendence Groups MumfordTate Cardinal

variable {k : Type} [Field k] [Algebra ℚ k] (X : Cell (SchFT k)) (a : ℤ) (j : ℕ)

abbrev Betti (t : k →ₐ[ℚ] ℂ) := X.HB (Sp.pt t.toRingHom) ℚ a

def twisted (t : k →ₐ[ℚ] ℂ) (v : Betti X a t) :
    X.HB (Sp.pt t.toRingHom) ℂ a :=
  (2 * Real.pi * Complex.I) ^ j • X.castB (Sp.pt t.toRingHom) a ℚ ℂ v

def etale (t : k →ₐ[ℚ] ℂ) (v : Betti X a t) (p : Nat.Primes) : X.ET p a :=
  X.BET (Sp.pt t.toRingHom) p a v

/-- Coordinates in the scalar extension of a single k-basis. -/
def expand {n : Type} [Fintype n] (b : Module.Basis n k (X.HD a))
    (t : k →ₐ[ℚ] ℂ) (z : n → ℂ) : X.HB (Sp.pt t.toRingHom) ℂ a :=
  ∑ u, z u • X.period t.toRingHom a (b u)

theorem expand_injective [Cell.Frames.PeriodBC] {n : Type} [Fintype n]
    (b : Module.Basis n k (X.HD a)) (t : k →ₐ[ℚ] ℂ) :
    Function.Injective (expand X a b t) := by
  let h := Cell.Frames.PeriodBC.bc X t.toRingHom a
  have e : expand X a b t = (h.basis b).equivFun.symm := by
    funext z
    simp only [expand, Module.Basis.equivFun_symm_apply, IsBC.basis_apply]
  rw [e]
  exact LinearEquiv.injective _

/-- Paired conclusion at the ground field, with a simultaneous denominator,
including every choice of extension of each embedding change. -/
def Paired (H : ∀ t, Betti X a t → Prop) (i : k →ₐ[ℚ] ℂ) (v : Betti X a i) : Prop :=
  ∃ d : X.HD a, X.period i.toRingHom a d = twisted X a j i v ∧
    (∃ D : ℤ, D ≠ 0 ∧ ∀ l : Nat.Primes, ∃ z : X.ETZ l a,
      D • etale X a i v l = (X.etTower l a).toRat z) ∧
    ∀ t : k →ₐ[ℚ] ℂ, ∃! w : Betti X a t, H t w ∧
      X.period t.toRingHom a d = twisted X a j t w ∧
      ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ.toAlgHom.comp i = t →
        ∀ l : Nat.Primes, etale X a t w l =
          twistFactor l j σ.toRingEquiv • etale X a i v l

/-- Word the complex version in the same basis on each conjugate fibre. -/
def Conjugates (H : ∀ t, Betti X a t → Prop) (i : k →ₐ[ℚ] ℂ) (v : Betti X a i) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m) k (X.HD a)) (z : Fin m → ℂ),
    expand X a b i z = twisted X a j i v ∧
    ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ w : Betti X a (σ.toAlgHom.comp i), H _ w ∧
      expand X a b (σ.toAlgHom.comp i) (σ ∘ z) = twisted X a j _ w ∧
      ∀ l : Nat.Primes, etale X a _ w l =
        twistFactor l j σ.toRingEquiv • etale X a i v l

variable [IsAlgClosed k] [ArtinKit] [Cell.Frames.PeriodBC]

theorem geometric_descent (ht : Algebra.trdeg ℚ k < ℵ₀)
    (H : ∀ t, Betti X a t → Prop) (i : k →ₐ[ℚ] ℂ) (v : Betti X a i)
    (hc : Conjugates X a j H i v) : Paired X a j H i v := by
  obtain ⟨m,b,z,hz,hs⟩ := hc
  have hzfix (σ : ℂ ≃ₐ[ℚ] ℂ) (hi : σ.toAlgHom.comp i = i) : σ ∘ z = z := by
    have hg : galCRes σ.toRingEquiv = 1 := by
      have h : σ.toRingEquiv.toRingHom.comp i.toRingHom =
          (1 : GalC).toRingHom.comp i.toRingHom := congrArg AlgHom.toRingHom hi
      rw [same_restriction h, map_one]
    have h := hs σ
    rw [hi] at h
    obtain ⟨w, _, hw, he⟩ := h
    have hwv : w = v := by
      let l : Nat.Primes := ⟨2, Nat.prime_two⟩
      apply BET_injective X (Sp.pt i.toRingHom) a l
      simpa only [etale, twistFactor, hg, map_one, Units.val_one, PadicInt.coe_one,
        one_pow, one_smul] using he l
    apply expand_injective X a b i
    rw [hw, hwv, hz]
  obtain ⟨c,hc,_⟩ := descend_column i z hzfix
  let d := ∑ u, c u • b u
  have hd (t : k →ₐ[ℚ] ℂ) :
      X.period t.toRingHom a d = expand X a b t (t ∘ c) := by
    simp only [d, expand, map_sum, map_smulₛₗ, Function.comp_apply]
    rfl
  refine ⟨d, (hd i).trans (hc ▸ hz), common_integral_lift X _ a v, ?_⟩
  intro t
  obtain ⟨σ, rfl⟩ := extend_embedding ht i t
  obtain ⟨w,hw,hp,he⟩ := hs σ
  refine ⟨w, ⟨hw, ?_, ?_⟩, ?_⟩
  · rw [hd, ← hp, ← hc]
    rfl
  · intro τ hτ l
    have hr : τ.toRingEquiv.toRingHom.comp i.toRingHom =
        σ.toRingEquiv.toRingHom.comp i.toRingHom := congrArg AlgHom.toRingHom hτ
    rw [twistFactor_independent hr]
    exact he l
  · intro y hy
    let l : Nat.Primes := ⟨2, Nat.prime_two⟩
    apply BET_injective X _ a l
    exact (hy.2.2 σ rfl l).trans (he l).symm

/-- Reconstruct the conjugate statement from the single descended class. -/
theorem paired_iff_conjugates (ht : Algebra.trdeg ℚ k < ℵ₀)
    (H : ∀ t, Betti X a t → Prop) (i : k →ₐ[ℚ] ℂ) (v : Betti X a i) :
    Paired X a j H i v ↔ Conjugates X a j H i v := by
  refine ⟨?_, geometric_descent X a j ht H i v⟩
  rintro ⟨d, hd, _, hall⟩
  obtain ⟨m, ⟨r⟩⟩ := Cell.Frames.Existence.assemblyStep.fin X i.toRingHom a
  let c : Fin m → k := fun u => r.d.repr d u
  have eval (t : k →ₐ[ℚ] ℂ) : expand X a r.d t (t ∘ c) = X.period t.toRingHom a d := by
    calc
      _ = X.period t.toRingHom a (∑ u, c u • r.d u) := by
        simp only [expand, map_sum, map_smulₛₗ, Function.comp_apply]
        rfl
      _ = _ := by rw [show (∑ u, c u • r.d u) = d from r.d.sum_repr d]
  refine ⟨m, r.d, i ∘ c, (eval i).trans hd, ?_⟩
  intro σ
  obtain ⟨w, ⟨hw, hp, he⟩, _⟩ := hall (σ.toAlgHom.comp i)
  exact ⟨w, hw, (eval _).trans hp, he σ rfl⟩

end AbsoluteHodge
