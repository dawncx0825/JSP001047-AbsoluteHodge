module

public import Geometry.Embedding
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Split

/-! Algebraic base fields. A single generated Tate line suffices for all
cohomological degrees. In this case no sheet or variation is assumed. -/

@[expose] public section
namespace AbsoluteHodge
open Matrix AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Groups MumfordTate.Spec Arith.Local

variable {K : Type} [Field K] [CharZero K] {s : K →ₐ[ℚ] ℂ}
    {Y : SchFT K} {j : ℕ} {n : Type} [DecidableEq n] [Fintype n]
    (R : (Cell.single Y).Frames s.toRingHom (2 * (j : ℤ)) n)
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

def HasTateLine (s : K →+* ℂ) : Prop :=
  ∃ T : Lens s Unit, Generated s T ∧ T.TateAction LI.hod ∧
    ∀ (p : Nat.Primes) (σ : GalAt s),
      (gl1 (T.T (.et p σ))).val = stdEmb p (twistFactor p 1 σ.val)

theorem invariant_of_hodge (T : Lens s.toRingHom Unit) (ht : T.TateAction LI.hod)
    (hop : IsOpposed R.W R.F (fun q => conjSub (R.F q)))
    (hw : R.W (2 * j) = ⊤)
    (v : Betti (Cell.single Y) (2 * (j : ℤ)) s) (h : Hodge Y j s v) :
    ((R.lens.tateTwist T j).restrict ⊤ LI.hod).IsInvariant
      (vecMap (algebraMap ℚ ℂ) (R.b.equivFun v)) := by
  let w := vecMap (algebraMap ℚ ℂ) (R.b.equivFun v)
  have hr : IsRationalPoint ℚ w := isRationalPoint_vecMap _
  have hc : star w = w := hr Complex.conjAe.toRingEquiv (.rat _)
  have hf : w ∈ R.F j := hodge_in_frame R v h
  have hw' : w ∈ R.W ((j : ℤ) + j) := by rw [← two_mul,hw]; trivial
  have hp : w ∈ delignePiece R.W R.F (fun q => conjSub (R.F q)) (j,j) :=
    inf_le_delignePiece _ _ _ (j,j) ⟨⟨hw',hf⟩,(mem_conjSub _ _).mpr (by rwa [hc])⟩
  have he : w ∈ hodgeSpace R.hod (j,j) :=
    (Classical.epsilon_spec (exists_hodge_action hop.internal)) _ hp
  refine RSys.isInvariant_iff.mpr ⟨hr,isRationalPoint_top _,fun z => ?_⟩
  change ((R.lens.tateTwist T j).T (.hod z)).val *ᵥ w = w
  rw [RSys.tateTwist_T, ht, gl_smul_val, smul_mulVec, R.lens_hod,
    mem_hodgeSpace.mp he z,smul_smul,hodgeChar_apply]
  simp [Units.val_inv_eq_inv_val,← mul_pow,← mul_assoc]

theorem algebraic_columns [Algebra.IsAlgebraic ℚ K] (a : Assertions K)
    (line : HasTateLine s.toRingHom) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (hop : IsOpposed R.W R.F (fun q => conjSub (R.F q))) (hw : R.W (2 * j) = ⊤)
    (v : Betti (Cell.single Y) (2 * (j : ℤ)) s) (h : Hodge Y j s v) (p : Nat.Primes) :
    (Set.range (etColumn R p j v)).Finite := by
  obtain ⟨T,hT,hA,hE⟩ := line
  have g : Generated s.toRingHom R.lens := .of ⟨Y,hs,hp,_,R,rfl⟩
  have gt := (Primitive s.toRingHom).tensorClosed_generate.tateTwist g hT (j : ℤ)
  have hf := compared_orbit (algebraic_compared a _ gt) (invariant_of_hodge R T hA hop hw v h) p
  apply hf.subset
  rintro _ ⟨σ,rfl⟩
  refine ⟨σ,?_⟩
  dsimp only
  rw [RSys.tateTwist_T,gl_smul_val,smul_mulVec,Units.val_zpow_eq_zpow_val,hE,R.lens_et]
  simp [etColumn,twistFactor]

theorem algebraic_fiber_orbit [ArtinKit] [Algebra.IsAlgebraic ℚ K] (a : Assertions K)
    (line : HasTateLine s.toRingHom) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (hop : IsOpposed R.W R.F (fun q => conjSub (R.F q))) (hw : R.W (2 * j) = ⊤)
    (v : Betti (Cell.single Y) (2 * (j : ℤ)) s) (h : Hodge Y j s v) (p : Nat.Primes)
    {L : Type} [Field L] [Algebra K L] [IsAlgClosure K L] {t : L →+* ℂ}
    (e' : t.comp (algebraMap K L) = s.toRingHom)
    {D : Cell (SchFT L)} {u : D.Along (Cell.single Y) (Sp.map (algebraMap K L))}
    (hu : u.IsCart) :
    ∃ ht' : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s.toRingHom,
      ∃ S : Set (D.ET p (2 * (j : ℤ))), S.Finite ∧
      ∀ τ : Gal(L/K), (∃ σ : GalAt s.toRingHom, ∀ z, σ.val (t z) = t (τ z)) ∧
        ∀ σ : GalAt s.toRingHom, (∀ z, σ.val (t z) = t (τ z)) →
          twistFactor p j σ.val • (galoisAlong hu τ).pullET p (2 * (j : ℤ))
            (u.etLift p (2 * (j : ℤ)) ht' v) ∈ S := by
  have ht' : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s.toRingHom := by
    rw [Sp.map_pt,Sp.toRingHom_pt,e']
  have hf := algebraic_columns R a line hs hp hop hw v h p
  exact ⟨ht',_,fiber_orbit R hu ht' p j v hf,
    fun τ => ⟨galAt_exists e' τ,fun σ hσ => ⟨τ,σ,hσ,rfl⟩⟩⟩

end AbsoluteHodge
