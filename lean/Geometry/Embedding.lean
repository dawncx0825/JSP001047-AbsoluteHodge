module
public import Geometry.ChosenFiber

/-! At the specified embedding it suffices to check that the point is
the image of a transcendence basis. -/

public section
namespace AbsoluteHodge
open Matrix AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Groups MumfordTate.Spec MumfordTate.Spec.View MumfordTate.Spec.Patch Arith.Local Curves

theorem constants_dense : DenseRange (algebraMap qbar ℂ) := by
  have hI : Complex.I ∈ qbar := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [Complex.I_sq]; exact isIntegral_one.neg)
  let P := fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * Complex.I
  have hp : Continuous P := by unfold P; fun_prop
  have h : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  intro z
  have e : P (z.re,z.im) = z := Complex.re_add_im z
  rw [← e]
  apply (h.prodMap h).induction_on (p := fun x => P x ∈ closure (Set.range (algebraMap qbar ℂ)))
    _ (isClosed_closure.preimage hp)
  rintro ⟨a,b⟩
  apply subset_closure
  simp only [P,Prod.map,Complex.ofReal_ratCast]
  exact ⟨⟨_,qbar.add_mem (qbar.algebraMap_mem a)
    (qbar.mul_mem (qbar.algebraMap_mem b) hI)⟩, rfl⟩

variable {K : Type} [Field K] [Algebra ℚ K] {s : K →ₐ[ℚ] ℂ}
    {Y : SchFT K} {j : ℕ} {n : Type} [DecidableEq n] [Fintype n]
    (R : (Cell.single Y).Frames s.toRingHom (2 * (j : ℤ)) n)
    {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
    {X : V.Pan n} {B : Matrix n n ℂ}

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

theorem orbit_at_embedding [ArtinKit] (pure : PureFor X 0 B) (hl : LoopLaw V)
    (hs : ∀ Z : Obs a n, Z.F = (fun x γ => X.F (.hod x γ)) → PacketSheets Z qbar)
    (z : Fin r → K) (hz : IsTranscendenceBasis ℚ z) (b : Route a) (hb : b.1.val = s ∘ z) (hR : RealizesTwist R X b)
    {F : Type} [CommRing F] {e : F →+* ℂ}
    {x : DOpen f} {γ : πpath a x} {d : GalAt e → V.Γ}
    (ht : Compared (specialize X γ d)) (hg : Generates d)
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
  have ha : AlgebraicIndependent ℚ b.1.val := by
    rw [hb]
    exact hz.1.map (f := s) s.injective.injOn
  exact chosen_fiber_orbit R pure hl constants_dense hs b
    ((Algebra.IsAlgebraic.algebraicIndependent_iff ℚ qbar).mp ha) hR ht hg v h p e' hu

end AbsoluteHodge
