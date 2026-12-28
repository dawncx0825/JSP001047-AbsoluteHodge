module
public import CommonBridge.Ready
public import Bridge.ArtinTensor
public import Bridge.KillOrbit
public import Bridge.ReadTwist

/-! Pointwise transport at every prime and on the complex period column,
from the common monodromy theorem and rationality on invariant tensors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence Groups Arith.Local MumfordTate

variable (geo : GeoPred) (t : Sys ⊥ Unit)

structure ComparisonInputs : Prop where
  closed : GeoClosed geo
  measure : M.Measures geo t M.trivialAppend
  etale : AllRat geo (fun _ _ _ X => X.Etale)
  perm : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [DecidableEq (L →+* ℂ)],
    ∃ (A : Sys ⊥ (L →+* ℂ)) (d : (L →+* ℂ) → L), geo ⊥ A ∧ (periodEtale A).ArtinSystem d
  fixed : AllRat geo (fun _ _ _ X => RationalPeriods X ⟨2,Nat.prime_two⟩)

variable {geo t} {n : Type} [Fintype n] [DecidableEq n]
    {X : Sys ⊥ n} (h : ComparisonInputs geo t) (hx : geo ⊥ X)
local notation "dy" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)

include h hx in
theorem transfer_finite (u : n → ℚ)
    (hf : (Set.range fun γ => (X.rho dy γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u).Finite) :
    ∃ w : GK ⊥ → n → ℚ, (∀ (q : Nat.Primes) γ,
      (X.rhoAdic q γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[q]) u =
        vecMap (algebraMap ℚ ℚ_[q]) (w γ)) ∧
      ∀ σ : GalC, σ ∘ (X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) u) =
        X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) (w (resBot σ)) := by
  classical
  have he := h.etale X hx
  obtain ⟨L,hL,hk⟩ := kill_orbit he dy u hf
  let : NumberField L := hL
  obtain ⟨A,d,hA,ha⟩ := h.perm L
  have hc := E.CommonTheorem.assembled geo t h.closed h.measure
    (X.sum A) ((h.closed.tens ⊥).sum hx hA)
  have hb := h.fixed (X.tens A) ((h.closed.tens ⊥).tens hx hA)
  obtain ⟨w,hw,hj⟩ := artin_transport ha dy he u hk (h.etale A hA) hc hb
  refine ⟨w,fun q γ => ?_, fun σ => ?_⟩
  · apply vecMap_injective (stdEmb q)
    rw [vecMap_mulVec, vecMap_vecMap, vecMap_vecMap,
      Subsingleton.elim ((stdEmb q).comp (algebraMap ℚ ℚ_[q])) (algebraMap ℚ ℂ)]
    have H := hw q γ
    rw [← he.map_rhoAdic] at H
    exact H
  · change vecMap σ.toRingHom _ = _
    rw [vecMap_mulVec,vecMap_vecMap,Subsingleton.elim
      (σ.toRingHom.comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ),← hj σ,
      mulVec_mulVec,← Units.val_mul,RSys.jump,mul_inv_cancel_left]
    rfl

local notation "sQ" => (Algebra.ofId ℚ ℂ)
include h hx in
theorem transfer_hodge (Y : SchFT ℚ) (hs : Smooth Y.π) (hp : IsProjective Y.π) (j : ℕ)
    (r : (Cell.single Y).Frames (sQ).toRingHom (2*(j:ℤ)) n)
    (hr : ReadsTwist Y j r X) (v : Betti (Cell.single Y) (2*(j:ℤ)) sQ) (hv : Hodge Y j sQ v) :
    ∃ w : GK ⊥ → n → ℚ, (∀ (q : Nat.Primes) γ,
      (X.rhoAdic q γ).val *ᵥ vecMap (algebraMap ℚ ℚ_[q]) (r.b.equivFun v) =
        vecMap (algebraMap ℚ ℚ_[q]) (w γ)) ∧
      ∀ σ : GalC, σ ∘ (X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) (r.b.equivFun v)) =
        X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) (w (resBot σ)) :=
  transfer_finite h hx _ (hodge_range_finite Y j r X hr hs hp v hv)

end AbsoluteHodge.Bridge
