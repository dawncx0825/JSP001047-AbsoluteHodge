module
public import Bridge.TateBetween
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths
public import Bridge.EtaleTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Galois
import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter

/-! The exact arithmetic path at the generic mark, on BSD's graded
Betti space. No finite-index restriction on the automorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry Matrix
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence Groups MumfordTate Arith.Local PeriodBounds MarkedSystems
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

variable {W : Hall} {d : ℕ} (Z : QP W.A) (pr : Z.Proj) (hd : Z.Dim d)
variable (s : W.Mark)
local notation "P" => ℚ_[2]


theorem chi_between (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc s a) :
    coeff ((W.chi 2 (W.via σ.toRingHom k))⁻¹) =
      ((cycl P (swapGal (RingHom.id ℂ) σ.toRingHom))⁻¹).val := by
  let := PeriodSystems.TateCharacter.Theory.holds
  let τ : ℂ ≃ₐ[ℚ] ℂ := { σ with commutes' := fun x => by simp }
  have cy : cycQ 2 (galCRes σ) = cyclotomicCharacter ℂ 2 σ :=
    cyclotomicCharacter_eq 2 (algebraMap qbar ℂ) _ _ (galCRes_coe σ)
  have eq : cycQ 2 (galCRes σ) =
      BSD.Common.cyc ℚ ⟨2,Fact.out⟩ (swapGal (RingHom.id ℂ) σ.toRingHom) :=
    character_eq (AlgHom.id ℚ ℂ) τ.toAlgHom τ rfl ⟨2,Fact.out⟩
  rw [Hall.chi_via,← cy,eq]
  rfl

include hd in
theorem pd_between (σ : ℂ ≃+* ℂ) (k : ∀ a, σ (W.loc W.zero a) = W.loc s a)
    (x y : Z.B (W.loc W.zero).toRingHom P) :
    let g := Z.galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom (a := (W.loc W.zero).toRingHom) (b := (W.loc s).toRingHom) rfl (RingHom.ext k)
    Z.pd pr (W.loc s).toRingHom P (g x) (g y) =
      coeff ((W.chi 2 (W.via σ.toRingHom k))⁻¹) ^ d * Z.pd pr (W.loc W.zero).toRingHom P x y := by
  rw [chi_between]
  suffices h : ∀ (b : W.A →+* ℂ) (e : σ.toRingHom.comp (W.loc W.zero).toRingHom = b),
      let g := Z.galAt P (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom (a := (W.loc W.zero).toRingHom) rfl e
      Z.pd pr b P (g x) (g y) =
        ((cycl P (swapGal (RingHom.id ℂ) σ.toRingHom))⁻¹).val ^ d * Z.pd pr (W.loc W.zero).toRingHom P x y from
    h (W.loc s).toRingHom (RingHom.ext k)
  intro b e
  subst b
  exact Z.pd_gal pr hd (W.loc W.zero).toRingHom (RingHom.id ℂ) σ.toRingHom P x y


variable {S : SchFT W.A} (hs : Smooth S.π) (hp : IsProjective S.π)
    {i j : ℤ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (m : GeometricFamilies.Marking W I (Cell.single S) i)
    (n : GeometricFamilies.Marking W J (Cell.single S) j)
    {A : HodgeSystem 2 W I} {M : HodgeSystem 2 W J}

def gramAt : Matrix I J ℚ :=
  Matrix.of fun a b =>
    (asQP S hs hp).pd (asQP_proj S hs hp) (W.loc s).toRingHom ℚ
      (basisAt hs hp m s a).val (basisAt hs hp n s b).val

theorem gram_at_injective (dim : (asQP S hs hp).Dim d)
    (h : m.DefinesRail A) (u : n.DefinesRail M)
    (h₀ : Function.Injective W.a) (h₁ : Function.Injective (W.loc s)) :
    gramAt s hs hp m n = gram hs hp m n := by
  let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath W.zero s)
  have h₂ : Function.Injective (W.loc W.zero) := by rw [Hall.loc_zero]; exact h₀
  obtain ⟨σ,k,e⟩ := W.via_full h₂ h₁ (W.sail (q.map W.loc))
  have a : A.tr W.zero s (W.via σ.toRingHom k) = 1 := by rw [e,A.tr_sail]
  have b : M.tr W.zero s (W.via σ.toRingHom k) = 1 := by rw [e,M.tr_sail]
  have c : coeff ((W.chi 2 (W.via σ.toRingHom k))⁻¹) = 1 := by
    rw [e,W.chi_sail 2,inv_one,coeff,Units.val_one,PadicInt.coe_one]
  ext x y
  let T := asQP S hs hp
  let p := asQP_proj S hs hp
  have v := pd_between T p dim s σ k (castVector hs hp m x).val (castVector hs hp n y).val
  dsimp only at v
  rw [vector_sail hs hp m s h σ k a,vector_sail hs hp n s u σ k b,c,one_pow,one_mul] at v
  apply (algebraMap ℚ P).injective
  exact (T.pd_coeff p (W.loc s).toRingHom (algebraMap ℚ P)
    (basisAt hs hp m s x).val (basisAt hs hp n s y).val).symm.trans (v.trans
      (T.pd_coeff p (W.loc W.zero).toRingHom (algebraMap ℚ P)
        (bettiBasis hs hp m x).val (bettiBasis hs hp n y).val))

#print axioms gram_at_injective
end AbsoluteHodge.Bridge.RankTest.Tate
