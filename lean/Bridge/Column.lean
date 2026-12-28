module
public import Geometry.Character
public import Bridge.GeometricOrbit
public import Bridge.Unconditional

/-! Finite twisted orbits on a geometric fiber give finite orbits of the
original columns in every Betti frame. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Groups MumfordTate.Spec Arith.Local

variable {n : Type} [Fintype n]

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
    {s : K →+* ℂ} {t : L →+* ℂ} {A : Cell (SchFT K)} {D : Cell (SchFT L)}
    {u : D.Along A (Sp.map (algebraMap K L))} {i : ℤ}
    [DecidableEq n] (r : A.Frames s i n)
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

open Cell Cell.Along

/- These two identities specialize the arguments in openai/math
25d68c07, MumfordTate/Realization/EtFibers and Spec/Transport.
We use only the unshifted maps. -/
omit [IsAlgClosure K L] [Algebra K L] in
private theorem column_pull_lift [ArtinKit] {F : Type} [Field F] [IsAlgClosed F] [IsAlgClosed L]
    {W : Cell (SchFT F)} {a : Sp F ⟶ Sp L} {b : Sp F ⟶ Sp K}
    {c : Sp L ⟶ Sp K} {v : (Sp F).pt ℂ}
    (g : W.Along D a) (f : D.Along A c) (e : a ≫ c = b)
    (p : Nat.Primes) (i : ℤ) (k : a.pt v = Sp.pt t) (h : c.pt (Sp.pt t) = Sp.pt s) (x) :
    g.pullET p i (f.etLift p i h x) =
      (g.comp' f _ e).etLift p i (pt_comp' k h e) x := by
  rw [etLift_apply,etLift_apply,pullB_comp' _ _ k h, Cell.Along.BET_pullB g]

omit [IsAlgClosure K L] in
theorem column_change_place [ArtinKit] [IsAlgClosed L] (p : Nat.Primes)
    (σ : GalAt s) (f : D.Along A (Sp.map (algebraMap K L)))
    {t' : L →+* ℂ}
    (h : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s)
    (h' : (Sp.map (algebraMap K L)).pt (Sp.pt t') = Sp.pt s)
    (e : ∀ a, σ.val (t a) = t' a) :
    Expresses (r.etAt p σ).val (fun j => f.etLift p i h (r.b j))
      (fun j => f.etLift p i h' (r.b j)) := by
  have base : Sp.map t' ≫ Sp.map (algebraMap K L) = Sp.map s := congrArg Scheme.pt.hom h'
  have ht : (Sp.map t').pt (Sp.pt σ.val.symm.toRingHom) = Sp.pt t := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext fun a =>
      (congrArg σ.val.symm (e a).symm).trans (σ.val.symm_apply_apply _))
  have hid : (Sp.map t').pt (Sp.pt (RingHom.id ℂ)) = Sp.pt t' := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  have initial : Expresses (r.etAt p σ).val
      (fun j => (A.bc (Sp.map s)).etLift p i (galAt_place σ⁻¹) (r.b j))
      (fun j => (A.bc (Sp.map s)).etLift p i (galAt_place 1) (r.b j)) :=
    FormsBasis.expresses
      (r.b.formsBasis.map_bc ((A.isCart_bc _).isBC_etLift ..))
      (r.b.formsBasis.map_bc ((A.isCart_bc _).isBC_etLift ..))
  apply Expresses.of_mapₛₗ
    ((D.isCart_bc (Sp.map t')).bijective_pullET_of_arch (Sp.pt (.id ℂ)) p i).injective
  simp_rw [column_pull_lift (D.bc _) f base p i ht h,column_pull_lift (D.bc _) f base p i hid h']
  rw [← ((D.bc _).comp' f _ base).bc_fac]
  simp_rw [etLift_apply,pullB_lcomp,Cell.BET_pullB]
  exact initial.map _

/-- Restrict the complex automorphism to the chosen algebraic closure,
then express the resulting twisted class in the lifted basis. -/
theorem columns_of_twisted_orbit (hu : u.IsCart) (e : t.comp (algebraMap K L) = s)
    (ht : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s)
    (p : Nat.Primes) (j : ℕ) (v : A.HB (Sp.pt s) ℚ i)
    (h : (Set.range fun τ : Gal(L/K) => fiberCharacter p j e τ •
      (galoisAlong hu τ).pullET p i (u.etLift p i ht v)).Finite) :
    (Set.range (etColumn r p j v)).Finite := by
  let : ArtinKit := ArtinKit.assembled
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have base : FormsBasis ℚ_[p] (fun j => u.etLift p i ht (r.b j)) :=
    r.b.formsBasis.map_bc (hu.isBC_etLift ..)
  obtain ⟨b,hb⟩ := base
  let emb := vecMap (stdEmb p) ∘ b.equivFun
  obtain ⟨ρ, _, hρ⟩ := (MumfordTate.Spec.restriction (s := s) (L := L)).2 t e
  apply (h.image emb).subset
  rintro _ ⟨σ,rfl⟩
  let τ := ρ σ
  have he : ∀ x, σ.val (t x) = t (τ x) := hρ σ
  refine ⟨_,⟨τ,rfl⟩,?_⟩
  simp only [fiberCharacter_apply e p j τ σ he]
  have sq : Sp.map τ.toRingHom ≫ Sp.map (algebraMap K L) = Sp.map (algebraMap K L) := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext τ.commutes)
  have eq : (r.etAt p σ).val =
      LinearMap.toMatrix b b ((galoisAlong hu τ).pullET p i) := by
    refine Expresses.unique ?_ (Expresses.toMatrix ..) b.linearIndependent
    rw [hb]
    let t₀ := σ.val.symm.toRingHom.comp t
    have hat : (Sp.map τ.toRingHom).pt (Sp.pt t₀) = Sp.pt t := by
      rw [Sp.map_pt,Sp.toRingHom_pt]
      refine congrArg Sp.pt (RingHom.ext fun a => ?_)
      change σ.val.symm (t (τ a)) = t a
      rw [← he,σ.val.symm_apply_apply]
    have hu' : (galoisAlong hu τ).comp' u _ sq = u := hu.act_fac _ sq
    simp_rw [column_pull_lift (galoisAlong hu τ) u sq p i hat ht,hu']
    exact column_change_place r p σ u _ ht (fun _ => σ.val.apply_symm_apply _)
  simp only [emb, Function.comp_apply, map_smul]
  have hv := lift_coordinates r.b b (u.etLift p i ht) (congrFun hb) v
  rw [Module.Basis.equivFun_apply] at hv
  rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b, ← eq, hv]
  have smul (a : ℚ_[p]) (w : n → ℚ_[p]) :
      vecMap (stdEmb p) (a • w) = (stdEmb p a) • vecMap (stdEmb p) w :=
    funext fun i => map_mul (stdEmb p) a (w i)
  rw [smul,vecMap_mulVec,vecMap_vecMap,
    Subsingleton.elim ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)]
  rfl

end

open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate
variable {K : Type} [Field K] [DecidableEq n]

theorem columns_of_geometric [Algebra K Qbar] [IsAlgClosure K Qbar]
    (X : SchFT K) (j : ℕ) (s : K →+* ℂ)
    (e : arch (algebraMap K Qbar) = s)
    (R : (Cell.single X).Frames s (2*(j:ℤ)) n)
    (v : (Cell.single X).HB (Sp.pt s) ℚ (2*(j:ℤ)))
    (h : GeometricFinite X j s e v) :
    (Set.range (etColumn R two j v)).Finite := by
  let c := X.cart (Sp.map (algebraMap K Qbar))
  have ht : (Sp.map (algebraMap K Qbar)).pt (Sp.pt qbarComplex.toRingHom) = Sp.pt s := by
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact congrArg Sp.pt e
  exact columns_of_twisted_orbit R (Cell.Along.isCart_singleCart c)
    (t := qbarComplex.toRingHom) e ht two j v h

/-- Finite dyadic orbit in any frame for the original rational Hodge class. -/
theorem hodge_columns [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (X : SchFT K) (hs : Smooth X.π) (hp : IsProjective X.π)
    (j : ℕ) (s : K →ₐ[ℚ] ℂ) (R : (Cell.single X).Frames s.toRingHom (2*(j:ℤ)) n)
    (v : Betti (Cell.single X) (2*(j:ℤ)) s) (hv : Hodge X j s v) :
    (Set.range (etColumn R two j v)).Finite := by
  let : Algebra K Qbar := (point s).toRingHom.toAlgebra
  let : IsAlgClosure K Qbar := closure_at s
  exact columns_of_geometric X j s.toRingHom (arch_point s) R v (hodge_geometric_orbit X hs hp j s v hv)

end AbsoluteHodge.Bridge
