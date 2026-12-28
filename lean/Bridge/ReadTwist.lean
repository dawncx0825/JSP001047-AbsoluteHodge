module
public import Bridge.Column
import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-! Read a Tate-twisted geometric column in the étale slots of a
realization system over the rational field. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups MumfordTate MumfordTate.Spec Arith.Local

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local notation "sQ" => Algebra.ofId ℚ ℂ
variable {n : Type} [Fintype n] [DecidableEq n]
    (Y : SchFT ℚ) (j : ℕ)
    (r : (Cell.single Y).Frames (sQ).toRingHom (2*(j:ℤ)) n)
    (S : Sys ⊥ n)

def ReadsTwist : Prop :=
  ∀ (p : Nat.Primes) (σ : GalAt (sQ).toRingHom),
    (S.rho p (resBot σ.val)).val =
      stdEmb p (twistFactor p j σ.val) •
        (GeneralLinearGroup.map (stdEmb p) (r.etAt p σ)).val

theorem readsTwist_of_slots (X : Sys ⊥ n) (T : Sys ⊥ Unit)
    (hx : ∀ (p : Nat.Primes) (σ : GalAt (sQ).toRingHom),
      X.rho p (resBot σ.val) = r.lens.T (.et p σ))
    (ht : ∀ (p : Nat.Primes) (σ : GalAt (sQ).toRingHom),
      (gl1 (T.rho p (resBot σ.val))).val = stdEmb p (twistFactor p 1 σ.val)) :
    ReadsTwist Y j r (X.tateTwist T (j:ℤ)) := by
  intro p σ
  change ((X.tateTwist T (j:ℤ)).T (.et p (resBot σ.val))).val = _
  rw [RSys.tateTwist_T, gl_smul_val, Units.val_zpow_eq_zpow_val,
    RSys.T_et, RSys.T_et, ht, hx, r.lens_et]
  simp [twistFactor]

theorem resBot_rat_surjective :
    Function.Surjective (fun σ : GalAt (sQ).toRingHom => resBot σ.val) := by
  intro γ
  obtain ⟨σ,hσ⟩ := (galRes_surjective.comp galCEqv.surjective) γ.val
  exact ⟨⟨σ, fun q => (galCEqv σ).commutes q⟩, Subtype.ext hσ⟩

theorem column_at (h : ReadsTwist Y j r S)
    (v : Betti (Cell.single Y) (2*(j:ℤ)) sQ)
    (p : Nat.Primes) (σ : GalAt (sQ).toRingHom) :
    etColumn r p j v σ =
      (S.rho p (resBot σ.val)).val *ᵥ vecMap (algebraMap ℚ ℂ) (r.b.equivFun v) := by
  rw [h p σ, smul_mulVec]
  rfl

theorem column_range (h : ReadsTwist Y j r S)
    (v : Betti (Cell.single Y) (2*(j:ℤ)) sQ) (p : Nat.Primes) :
    Set.range (etColumn r p j v) =
      Set.range fun γ => (S.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) (r.b.equivFun v) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨σ,rfl⟩
    exact ⟨_,(column_at Y j r S h v p σ).symm⟩
  · rintro _ ⟨γ,rfl⟩
    obtain ⟨σ,rfl⟩ := resBot_rat_surjective γ
    exact ⟨σ,column_at Y j r S h v p σ⟩

theorem hodge_range_finite (h : ReadsTwist Y j r S) (hs : Smooth Y.π)
    (hp : IsProjective Y.π) (v : Betti (Cell.single Y) (2*(j:ℤ)) sQ)
    (hv : Hodge Y j sQ v) :
    (Set.range fun γ =>
      (S.rho two γ).val *ᵥ vecMap (algebraMap ℚ ℂ) (r.b.equivFun v)).Finite := by
  rw [← column_range Y j r S h v two]
  exact hodge_columns Y hs hp j sQ r v hv

end AbsoluteHodge.Bridge
