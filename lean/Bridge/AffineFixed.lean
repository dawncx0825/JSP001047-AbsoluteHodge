module
public import Bridge.AffineCart

/-! Spread only the source of the arrow. Keep the given target over
the original ring, using the fixed-base tower of Geo/Spread/Along. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence Spread
set_option maxHeartbeats 1600000
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]

abbrev stage (z : Finset K) := Algebra.adjoin R (z : Set K)

def base (i : WithTop (Finset K)) : (RingTower.fg R K).spec.obj i ⟶ Sp R :=
  WithTop.recTopCoe (Sp.map (algebraMap R K))
    (fun s => Sp.map (algebraMap R (stage R K s))) i

lemma natural {i j} (h : i ≤ j) :
    (RingTower.fg R K).spec.map h ≫ base R K i = base R K j := by
  induction i using WithTop.recTopCoe with
  | top => obtain rfl := top_le_iff.mp h; rw [Tower.map_refl, Category.id_comp]
  | coe i =>
    induction j using WithTop.recTopCoe with
    | top => exact (Sp.map_comp ..).symm
    | coe j => exact (Sp.map_comp ..).symm

variable {R K}

lemma uniform_dim {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good] {X : ∀ i : Scope c, SFT (S.obj i.idx)}
    (u : Unif S X) (m : ℕ) (h : Smooth (X ⊤).π) (dm : ∀ y, (X ⊤).π.rdim y = m) :
    ∀ᶠ i in stages (Scope c), ∀ y, (X i).π.rdim y = m :=
  u.cartesian.spread_rdim u.lfp (fun n => n = m) h dm


def FixedAt (m : ℕ) (X : SchFT R) {A : SchFT K} (r : A ⟶ X.baseChange (Sp.map (algebraMap R K))) (z : Finset K) : Prop :=
      let T := stage R K z
      ∃ (P : SNC T) (g : P.U ⟶ X.baseChange (Sp.map (algebraMap R T)))
        (a : SFT.Cart (Sp.map T.val.toRingHom) A P.U)
        (x : SFT.Cart (Sp.map T.val.toRingHom) (X.baseChange (Sp.map (algebraMap R K)))
          (X.baseChange (Sp.map (algebraMap R T)))),
        a.Comm x r g ∧ IsAffine P.U.X ∧ ∀ y, P.U.π.rdim y = m

theorem fixed_target [CharZero K] [Resolution] {A : SchFT K} [Smooth A.π] [IsAffine A.X]
    (X : SchFT R) (fp : IsFP X.π) (r : A ⟶ X.baseChange (Sp.map (algebraMap R K)))
    (m : ℕ) (dim : ∀ y, A.π.rdim y = m) :
    ∀ᶠ z : Finset K in atTop, FixedAt m X r z := by
  obtain ⟨M,hM,_⟩ := SnPair.compactify_affine A
  have fa : IsFP A.π := by rw [← hM]; constructor
  let S := (RingTower.fg R K).spec
  obtain ⟨c,A',⟨u⟩⟩ := (spread_obj S A fa).exists
  have hb : FixedBase S (fun i : Scope c => base R K i.idx) :=
    fun _ _ _ => natural ..
  let v := hb.baseChange X fp
  obtain ⟨d,hcd,g,hg⟩ := (u.spread_hom v r).exists
  have sa := SnPairSpread.eventual (u.res hcd) ⟨M,hM⟩
  have af := (u.res hcd).spread (@IsAffineHom) (inferInstanceAs (IsAffineHom A.π))
  have dm := uniform_dim (u.res hcd) m (inferInstanceAs (Smooth A.π)) dim
  refine From.start d ((af.and (sa.and dm)).from_scope.mono ?_)
  intro i hdi ok
  let j := Scope.of i hdi
  have h := hg (show j ≤ ⊤ from le_top)
  suffices claim : ∀ (B : SchFT (stage R K i)) (a : SFT.Cart (Sp.map (stage R K i).val.toRingHom) A B)
      (f : B ⟶ X.baseChange (Sp.map (algebraMap R (stage R K i)))),
      a.Comm ((v.res hcd).cart (show j ≤ ⊤ from le_top)) r f →
      IsAffineHom B.π → (∃ P : SNC (stage R K i), P.U = B) → (∀ y, B.π.rdim y = m) → FixedAt m X r i by
    exact claim _ _ _ h (ok ⊥).1 (ok ⊥).2.1 (ok ⊥).2.2
  intro B a f sq aff hP hd
  obtain ⟨P,rfl⟩ := hP
  exact ⟨P,f,a,_,sq,isAffine_of_isAffineHom P.U.π,hd⟩

#print axioms fixed_target
end AbsoluteHodge.Bridge.Affine
