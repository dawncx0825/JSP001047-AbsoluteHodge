module
public import Bridge.PullTransfer
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers

/-! Restrict columns of a rational realization to a single embedding of
an algebraic extension. Only the pulled back class needs to be Hodge. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Groups MumfordTate MumfordTate.Spec Arith.Local

local notation "sQ" => (Algebra.ofId ℚ ℂ)
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (X : SchFT ℚ) (j : ℕ)
    (r : (Cell.single X).Frames (sQ).toRingHom (2*(j:ℤ)) n)
    (S : Sys ⊥ n) (hr : ReadsTwist X j r S)
    {K : Type} [Field K] [Algebra ℚ K] {Y : SchFT K}
    (f : Cell.Along (Cell.single Y) (Cell.single X) (Sp.map (algebraMap ℚ K)))
    (t : K →ₐ[ℚ] ℂ) (b : (Cell.single Y).Frames t.toRingHom (2*(j:ℤ)) m)
local notation "a" => (2*(j:ℤ))
local notation "ht" => (Geo.hol_pt_comp (Subsingleton.elim
  (t.toRingHom.comp (algebraMap ℚ K)) (AlgHom.toRingHom sQ)))

/- Étale part of the square in MumfordTate/Spec/Along, using only
change of place and base change for the complex fiber. -/
private theorem sub_square (p : Nat.Primes) (σ : GalAt t.toRingHom)
    (τ : GalAt (sQ).toRingHom) (he : τ.val = σ.val) :
    let B := (LinearMap.toMatrix r.b b.b (pullQ X j f t)).map (algebraMap ℚ ℂ)
    (GeneralLinearGroup.map (stdEmb p) (b.etAt p σ)).val * B =
      B * (GeneralLinearGroup.map (stdEmb p) (r.etAt p τ)).val := by
  let : ArtinKit := ArtinKit.assembled
  let g := (Cell.single Y).bc (Sp.map t.toRingHom)
  have sq : Sp.map t.toRingHom ≫ Sp.map (algebraMap ℚ K) = Sp.map (algebraMap ℚ ℂ) := by
    rw [← Sp.map_comp, Subsingleton.elim (t.toRingHom.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
  have h₁ := galAt_place σ⁻¹
  have h₂ := galAt_place (s := t.toRingHom) 1
  have hf := column_change_place r p τ (g.comp' f _ sq)
    (t := σ.val.symm.toRingHom) (t' := (1 : GalAt t.toRingHom).val.toRingHom)
    (Cell.Along.pt_comp' h₁ ht sq) (Cell.Along.pt_comp' h₂ ht sq)
    (fun z => by rw [he]; exact σ.val.apply_symm_apply z)
  simp_rw [Cell.Along.etLift_comp' g f sq p a h₁ ht,
    Cell.Along.etLift_comp' g f sq p a h₂ ht] at hf
  have h₃ : FormsBasis ℚ_[p] (fun x => g.etLift p a h₁ (b.b x)) :=
    b.b.formsBasis.map_bc (((Cell.single Y).isCart_bc _).isBC_etLift ..)
  have h₄ : FormsBasis ℚ_[p] (fun x => g.etLift p a h₂ (b.b x)) :=
    b.b.formsBasis.map_bc (((Cell.single Y).isCart_bc _).isBC_etLift ..)
  have hb : Expresses (b.etAt p σ).val (fun x => g.etLift p a h₁ (b.b x))
      (fun x => g.etLift p a h₂ (b.b x)) := FormsBasis.expresses h₃ h₄
  have eq := hf.square hb
    ((Expresses.toMatrix r.b b.b (pullQ X j f t)).mapₛₗ (g.etLift p a h₁))
    ((Expresses.toMatrix r.b b.b (pullQ X j f t)).mapₛₗ (g.etLift p a h₂))
    h₄.linearIndependent
  have eq' := congrArg (·.map (stdEmb p)) eq
  have extRat (A : Matrix m n ℚ) :
      (A.map (algebraMap ℚ ℚ_[p])).map (stdEmb p) = A.map (algebraMap ℚ ℂ) := by
    ext i k
    exact DFunLike.congr_fun
      (Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)) (A i k)
  rw [Matrix.map_mul, Matrix.map_mul, extRat] at eq'
  exact eq'

omit [DecidableEq m] in
private theorem sub_betti (z : n → ℂ) :
    f.pullB ℂ a ht (r.B z) =
      b.B ((LinearMap.toMatrix r.b b.b (pullQ X j f t)).map (algebraMap ℚ ℂ) *ᵥ z) := by
  have hb : Expresses ((LinearMap.toMatrix r.b b.b (pullQ X j f t)).map (algebraMap ℚ ℂ))
      (fun x => f.pullB ℂ a ht (r.bc x)) b.bc := by
    constructor
    intro x
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    exact (f.postS_pullB a ht (algebraMap ℚ ℂ).toAddMonoidHom (r.b x)).symm.trans
      (b.castB_repr (pullQ X j f t (r.b x)))
  rw [r.B_apply, map_sum, b.B_apply]
  simp only [map_smul]
  exact hb.mulVec z

include hr in
theorem sub_column (u : Betti (Cell.single X) a sQ)
    (p : Nat.Primes) (σ : GalAt t.toRingHom) :
    f.pullB ℂ a ht (r.B ((S.rho p (resBot σ.val)).val *ᵥ
      vecMap (algebraMap ℚ ℂ) (r.b.equivFun u))) =
      b.B (etColumn b p j (pullQ X j f t u) σ) := by
  let τ : GalAt (sQ).toRingHom := ⟨σ.val, fun x => (galCEqv σ.val).commutes x⟩
  have hh := sub_square X j r f t b p σ τ rfl
  dsimp only at hh
  change f.pullB ℂ a ht (r.B ((S.rho p (resBot τ.val)).val *ᵥ _)) = _
  rw [sub_betti X j r f t b, hr p τ, smul_mulVec, mulVec_smul, mulVec_mulVec, ← hh,
    ← mulVec_mulVec, ← vecMap_mulVec, Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
  rfl

include hr in
theorem sub_orbit_of_finite (u : Betti (Cell.single X) a sQ)
    (hf : (Set.range (etColumn b two j (pullQ X j f t u))).Finite) :
    (Set.range fun σ : GalAt t.toRingHom =>
      f.pullB ℂ a ht (r.B ((S.rho two (resBot σ.val)).val *ᵥ
        vecMap (algebraMap ℚ ℂ) (r.b.equivFun u)))).Finite := by
  apply (hf.image b.B).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,⟨σ,rfl⟩,(sub_column X j r S hr f t b u two σ).symm⟩

include hr b in
theorem sub_orbit [Algebra.IsAlgebraic ℚ K] (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (u : Betti (Cell.single X) a sQ) (hu : Hodge Y j t (pullQ X j f t u)) :
    (Set.range fun σ : GalAt t.toRingHom =>
      f.pullB ℂ a ht (r.B ((S.rho two (resBot σ.val)).val *ᵥ
        vecMap (algebraMap ℚ ℂ) (r.b.equivFun u)))).Finite :=
  sub_orbit_of_finite X j r S hr f t b u (hodge_columns Y hs hp j t b _ hu)

end AbsoluteHodge.Bridge
