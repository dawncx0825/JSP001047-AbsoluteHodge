module

public import Geometry.Fiber
public import Geometry.FixedPart

/-! From a weight-zero spread at a specified embedding to a Tate-twisted
orbit on the actual geometric fiber. Both specialization tests and the
flat-sheet input remain explicit hypotheses. -/

@[expose] public section
namespace AbsoluteHodge
open Matrix AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Groups MumfordTate.Spec MumfordTate.Spec.View MumfordTate.Spec.Patch Arith.Local Curves

variable {K : Type} [Field K] [Algebra ℚ K] {s : K →ₐ[ℚ] ℂ}
    {Y : SchFT K} {j : ℕ} {n : Type} [DecidableEq n] [Fintype n]
    (R : (Cell.single Y).Frames s.toRingHom (2 * (j : ℤ)) n)
    {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
    {X : V.Pan n} {B : Matrix n n ℂ}
    {k : Type} [Field k] [Algebra k ℂ]

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

omit [DecidableEq n] in
theorem hodge_in_frame (v : Betti (Cell.single Y) (2 * (j : ℤ)) s) (h : Hodge Y j s v) :
    vecMap (algebraMap ℚ ℂ) (R.b.equivFun v) ∈ R.F j := by
  apply (R.mem_F ..).mpr
  exact (R.B_repr v).symm ▸ h

/-- A weight-zero variation reads the chosen Hodge filtration and all
étale slots with twist j. This condition does not quantify over classes. -/
def RealizesTwist (X : V.Pan n) (b : Route a) : Prop :=
  X.F (.hod _ b.2) 0 = R.F j ∧
    ∀ (p : Nat.Primes) (σ : GalAt s.toRingHom), ∃ y : V.Γ,
      (X.T (.et p y)).val = (stdEmb p (twistFactor p j σ.val)) •
        (GeneralLinearGroup.map (stdEmb p) (R.etAt p σ)).val

theorem chosen_columns (pure : PureFor X 0 B) (hl : LoopLaw V)
    (hd : DenseRange (algebraMap k ℂ))
    (hs : ∀ Z : Obs a n, Z.F = (fun x γ => X.F (.hod x γ)) → FixedSheets Z k)
    (b : Route a) (hx : AlgebraicIndependent k b.1.val) (hR : RealizesTwist R X b)
    {F : Type} [CommRing F] {e : F →+* ℂ}
    {x : DOpen f} {γ : πpath a x} {d : GalAt e → V.Γ}
    (ht : Compared (specialize X γ d)) (hg : Generates d)
    (v : Betti (Cell.single Y) (2 * (j : ℤ)) s) (h : Hodge Y j s v) (p : Nat.Primes) :
    (Set.range (etColumn R p j v)).Finite := by
  let w := vecMap (algebraMap ℚ ℂ) (R.b.equivFun v)
  have hr : IsRationalPoint ℚ w := isRationalPoint_vecMap _
  have hh : Holds X b w := by
    apply holds_iff.mpr
    refine ⟨hr,((pure.still b.2).fixed hr).mpr ?_⟩
    change w ∈ X.F (.hod _ b.2) 0
    rw [hR.1]
    exact hodge_in_frame R v h
  obtain ⟨Z,hZ⟩ := pure.obs hl
  have tr := chosen_tracks pure Z hZ hd (isolated_of_sheets Z k (hs Z hZ)) b hx w hh
  apply (finite_arithmetic_orbit pure.et ht hg p w tr).subset
  rintro _ ⟨σ,rfl⟩
  obtain ⟨y,hy⟩ := hR.2 p σ
  exact ⟨y,by dsimp only; rw [hy,smul_mulVec]; rfl⟩

theorem chosen_fiber_orbit [ArtinKit] (pure : PureFor X 0 B) (hl : LoopLaw V)
    (hd : DenseRange (algebraMap k ℂ))
    (hs : ∀ Z : Obs a n, Z.F = (fun x γ => X.F (.hod x γ)) → PacketSheets Z k)
    (b : Route a) (hx : AlgebraicIndependent k b.1.val) (hR : RealizesTwist R X b)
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
  have ht' : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s.toRingHom := by
    rw [Sp.map_pt,Sp.toRingHom_pt,e']
  have hf := chosen_columns R pure hl hd (fun Z hZ => sheets_of_packets Z k (hs Z hZ)) b hx hR ht hg v h p
  exact ⟨ht',_,fiber_orbit R hu ht' p j v hf,
    fun τ => ⟨galAt_exists e' τ,fun σ hσ => ⟨τ,σ,hσ,rfl⟩⟩⟩

end AbsoluteHodge
