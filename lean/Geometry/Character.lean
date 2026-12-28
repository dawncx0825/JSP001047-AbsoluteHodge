module

public import Geometry.AlgebraicOrbit

/-! The cyclotomic factor descends to the Galois group of the geometric
fiber. In particular the orbit bound is independent of choices of lifts. -/

@[expose] public noncomputable section
namespace AbsoluteHodge
open AlgebraicGeometry OAI.NumberTheory.Transcendence Groups MumfordTate.Spec Arith.Local

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
  {s : K →+* ℂ} {t : L →+* ℂ} (e : t.comp (algebraMap K L) = s)
  (p : Nat.Primes) (j : ℕ)
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

theorem factor_unique {τ : Gal(L/K)} {σ δ : GalAt s}
    (hσ : ∀ z, σ.val (t z) = t (τ z)) (hδ : ∀ z, δ.val (t z) = t (τ z)) :
    twistFactor p j σ.val = twistFactor p j δ.val := by
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  let : CharZero L := t.charZero
  let i : L →ₐ[ℚ] ℂ := { t with commutes' := fun a => by simp }
  exact twistFactor_independent (i := i)
    (RingHom.ext fun z => (hσ z).trans (hδ z).symm) p j

def fiberCharacter (e : t.comp (algebraMap K L) = s) : Gal(L/K) →* ℚ_[p] where
  toFun τ := twistFactor p j (galAt_exists e τ).choose.val
  map_one' := by
    rw [factor_unique p j (δ := 1) (galAt_exists e 1).choose_spec (fun _ => rfl)]
    simp [twistFactor]
  map_mul' τ υ := by
    let σ := (galAt_exists e τ).choose
    let δ := (galAt_exists e υ).choose
    have h : ∀ z, (σ * δ).val (t z) = t ((τ * υ) z) := fun z =>
      (congrArg σ.val ((galAt_exists e υ).choose_spec z)).trans
        ((galAt_exists e τ).choose_spec (υ z))
    rw [factor_unique p j (galAt_exists e (τ * υ)).choose_spec h]
    simp [twistFactor,σ,δ,map_mul,mul_pow]

theorem fiberCharacter_apply (τ : Gal(L/K)) (σ : GalAt s)
    (hσ : ∀ z, σ.val (t z) = t (τ z)) :
    fiberCharacter p j e τ = twistFactor p j σ.val :=
  factor_unique p j (galAt_exists e τ).choose_spec hσ

variable {A : Cell (SchFT K)} {D : Cell (SchFT L)}
  {u : D.Along A (Sp.map (algebraMap K L))} {i : ℤ}
  {n : Type} [Fintype n] [DecidableEq n]

theorem twisted_orbit_of_columns [ArtinKit] (R : A.Frames s i n) (hu : u.IsCart)
    (ht : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s) (v : A.HB (Sp.pt s) ℚ i) :
    (Set.range (etColumn R p j v)).Finite →
    (Set.range fun τ : Gal(L/K) => fiberCharacter p j e τ •
      (galoisAlong hu τ).pullET p i (u.etLift p i ht v)).Finite := by
  intro hf
  apply (fiber_orbit R hu ht p j v hf).subset
  rintro _ ⟨τ,rfl⟩
  exact ⟨τ,_,(galAt_exists e τ).choose_spec,rfl⟩

end AbsoluteHodge
