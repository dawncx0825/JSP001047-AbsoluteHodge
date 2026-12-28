module
public import Bridge.EtalePadic
public import AbsoluteHodge.GeometricDescent
public import OAI.NumberTheory.Transcendence.Arith.Local.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl

/-! Both cyclotomic factors describe the action on the same complex roots
of unity. The sign is fixed by the direction of the étale comparison. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate OAI.NumberTheory.Transcendence Groups MumfordTate Arith.Local
variable {k : Type} [Field k] [IsAlgClosed k] [Algebra ℚ k]
    (s t : k →ₐ[ℚ] ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) (h : σ.toAlgHom.comp s = t)
    (l : Nat.Primes) (j : ℕ)
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

include h in
theorem character_eq :
    cycQ l (galCRes σ.toRingEquiv) =
      BSD.Common.cyc ℚ l (swapGal s.toRingHom t.toRingHom) := by
  have a := cyclotomicCharacter_eq l.val (algebraMap qbar ℂ)
    (galCRes σ.toRingEquiv).toRingEquiv σ.toRingEquiv (by
      intro x
      change (galRes (galCEqv σ.toRingEquiv) x : ℂ) = σ (x : ℂ)
      rw [coe_galRes, galCEqv_apply]
      rfl)
  have b := cyclotomicCharacter_eq l.val qbarComplex.toRingHom
    (swapGal s.toRingHom t.toRingHom).toRingEquiv σ.toRingEquiv (by
      intro x
      change qbarComplex (swapGal s.toRingHom t.toRingHom x) = σ (qbarComplex x)
      rw [swapGal_spec, ← h]
      exact congrArg σ (apply_liftQbar s.toRingHom x))
  exact a.trans b.symm

include h in
theorem factor_eq :
    twistFactor l j σ.toRingEquiv = (cycl ℚ_[l] (swapGal s.toRingHom t.toRingHom)).val ^ j := by
  rw [twistFactor, character_eq s t σ h l]
  rfl

variable (X : SchFT k) (hs : Smooth X.π) (hp : IsProjective X.π) (a : ℤ)
local notation "D" => Cell.single X
local instance artinTwist : ArtinKit := ArtinKit.assembled

def moved (v : AbsoluteHodge.Betti (D) a s) : (D).HB (Sp.pt t.toRingHom) ℚ_[l] a :=
  (cycl ℚ_[l] (swapGal s.toRingHom t.toRingHom)).val ^ j •
    transport s.toRingHom t.toRingHom a X hs hp ℚ_[l]
      ((D).castB (Sp.pt s.toRingHom) a ℚ ℚ_[l] v)

include h in
theorem etale_iff_moved (v : AbsoluteHodge.Betti (D) a s)
    (w : AbsoluteHodge.Betti (D) a t) :
    etale (D) a t w l = twistFactor l j σ.toRingEquiv • etale (D) a s v l ↔
      (D).castB (Sp.pt t.toRingHom) a ℚ ℚ_[l] w = moved s t l j X hs hp a v := by
  rw [← ((D).jspBETIso (Sp.pt t.toRingHom) l a).injective.eq_iff,
      moved, map_smul, transport_rational, Cell.jspBETIso_castB, factor_eq s t σ h]
  rfl

end AbsoluteHodge.Bridge
