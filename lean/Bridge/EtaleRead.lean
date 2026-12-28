module
public import Bridge.ReadTwist

/-! Evaluate a twisted matrix identity in geometric étale cohomology.
The comparison works for an arbitrary morphism along the structure map. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups MumfordTate MumfordTate.Spec Arith.Local

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local notation "sQ" => Algebra.ofId ℚ ℂ
variable {n : Type} [Fintype n]

private theorem read_expresses {F V M : Type*} [Field F] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup M] [Module F M] {φ : ℚ →+* F}
    (b : Module.Basis n ℚ V) (f g : V →ₛₗ[φ] M)
    (A : Matrix n n F) (h : Expresses A (fun x => f (b x)) (fun x => g (b x)))
    (c : F) (v w : V)
    (e : (c • A) *ᵥ vecMap φ (b.equivFun v) = vecMap φ (b.equivFun w)) :
    g w = c • f v := by
  have hex (a : V →ₛₗ[φ] M) (z : V) :
      a z = ∑ x, vecMap φ (b.equivFun z) x • a (b x) := by
    conv => lhs; rw [← b.sum_repr z]
    simp only [map_sum, map_smulₛₗ, vecMap_apply, Module.Basis.equivFun_apply]
  rw [hex g w, hex f v, h.mulVec, ← e, smul_mulVec, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_smul, smul_eq_mul]

variable [DecidableEq n] (Y : SchFT ℚ) (j : ℕ)
local notation "d" => (2*(j:ℤ))
variable (r : (Cell.single Y).Frames (sQ).toRingHom (2*(j:ℤ)) n)
    (S : Sys ⊥ n) (hr : ReadsTwist Y j r S) (he : S.Etale)

include hr he in
theorem read_rhoAdic (q : Nat.Primes) (σ : GalAt (sQ).toRingHom) :
    (S.rhoAdic q (resBot σ.val)).val = twistFactor q j σ.val • (r.etAt q σ).val := by
  have h := hr q σ
  rw [← he.map_rhoAdic] at h
  ext a b
  apply (stdEmb q).injective
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact congrArg (fun B : Matrix n n ℂ => B a b) h

variable {k : Type} [Field k] [Algebra ℚ k] [IsAlgClosed k] {Z : SchFT k}

include hr he in
theorem etale_read
    (f : Cell.Along (Cell.single Z) (Cell.single Y) (Sp.map (algebraMap ℚ k)))
    (i t : k →ₐ[ℚ] ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) (e : σ.toAlgHom.comp i = t)
    (q : Nat.Primes) (v w : Betti (Cell.single Y) d sQ)
    (h : (S.rhoAdic q (resBot σ.toRingEquiv)).val *ᵥ
      vecMap (algebraMap ℚ ℚ_[q]) (r.b.equivFun v) =
      vecMap (algebraMap ℚ ℚ_[q]) (r.b.equivFun w)) :
    etale (Cell.single Z) d t (f.pullB ℚ d (Geo.hol_pt_comp
      (Subsingleton.elim (t.toRingHom.comp (algebraMap ℚ k)) (sQ).toRingHom)) w) q =
    twistFactor q j σ.toRingEquiv • etale (Cell.single Z) d i (f.pullB ℚ d (Geo.hol_pt_comp
      (Subsingleton.elim (i.toRingHom.comp (algebraMap ℚ k)) (sQ).toRingHom)) v) q := by
  let : ArtinKit := ArtinKit.assembled
  let τ : GalAt (sQ).toRingHom := ⟨σ.toRingEquiv, fun x => σ.commutes x⟩
  have hi := Geo.hol_pt_comp (Subsingleton.elim (i.toRingHom.comp (algebraMap ℚ k)) (sQ).toRingHom)
  have ht := Geo.hol_pt_comp (Subsingleton.elim (t.toRingHom.comp (algebraMap ℚ k)) (sQ).toRingHom)
  have hm := column_change_place r q τ f (t := i.toRingHom) (t' := t.toRingHom) hi ht
    (fun x => DFunLike.congr_fun e x)
  change (S.rhoAdic q (resBot τ.val)).val *ᵥ _ = _ at h
  rw [read_rhoAdic Y j r S hr he q τ] at h
  exact read_expresses r.b (f.etLift q d hi) (f.etLift q d ht) _ hm _ v w h

end AbsoluteHodge.Bridge
