module
public import Bridge.AffineFixed

/-! Finite families of maps can be spread using one source and the same
identifications with the target. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence Spread
set_option maxHeartbeats 1200000
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {I : Type}
def FamilyAt (m : ℕ) (X : SchFT R) {A : SchFT K} (r : I → (A ⟶ X.baseChange (Sp.map (algebraMap R K)))) (z : Finset K) : Prop :=
      let T := stage R K z
      ∃ (P : SNC T) (g : I → (P.U ⟶ X.baseChange (Sp.map (algebraMap R T))))
        (a : SFT.Cart (Sp.map T.val.toRingHom) A P.U)
        (x : SFT.Cart (Sp.map T.val.toRingHom) (X.baseChange (Sp.map (algebraMap R K)))
          (X.baseChange (Sp.map (algebraMap R T)))),
        (∀ i, a.Comm x (r i) (g i)) ∧ IsAffine P.U.X ∧ ∀ y, P.U.π.rdim y = m

theorem fixed_family [Finite I] [CharZero K] [Resolution] {A : SchFT K} [Smooth A.π] [IsAffine A.X]
    (X : SchFT R) (fp : IsFP X.π) (r : I → (A ⟶ X.baseChange (Sp.map (algebraMap R K))))
    (m : ℕ) (dim : ∀ y, A.π.rdim y = m) :
    ∀ᶠ z : Finset K in atTop, FamilyAt m X r z := by
  obtain ⟨M,hM,_⟩ := SnPair.compactify_affine A
  have fa : IsFP A.π := by rw [← hM]; constructor
  let S := (RingTower.fg R K).spec
  obtain ⟨c,A',⟨u⟩⟩ := (spread_obj S A fa).exists
  have hb : FixedBase S (fun i : Scope c => base R K i.idx) :=
    fun _ _ _ => natural ..
  let v := hb.baseChange X fp
  obtain ⟨d,hcd,hg⟩ := (From.all (fun i => u.spread_hom v (r i))).exists
  unfold Lifts at hg
  choose g ng using hg
  have sa := SnPairSpread.eventual (u.res hcd) ⟨M,hM⟩
  have af := (u.res hcd).spread (@IsAffineHom) (inferInstanceAs (IsAffineHom A.π))
  have dm := uniform_dim (u.res hcd) m (inferInstanceAs (Smooth A.π)) dim
  refine From.start d ((af.and (sa.and dm)).from_scope.mono ?_)
  intro i hdi ok
  let j := Scope.of i hdi
  have h (k : I) := ng k (show j ≤ ⊤ from le_top)
  suffices claim : ∀ (B : SchFT (stage R K i)) (a : SFT.Cart (Sp.map (stage R K i).val.toRingHom) A B)
      (f : I → (B ⟶ X.baseChange (Sp.map (algebraMap R (stage R K i))))),
      (∀ k, a.Comm ((v.res hcd).cart (show j ≤ ⊤ from le_top)) (r k) (f k)) →
      IsAffineHom B.π → (∃ P : SNC (stage R K i), P.U = B) → (∀ y, B.π.rdim y = m) → FamilyAt m X r i by
    exact claim _ _ (fun k => (g k).val j) h (ok ⊥).1 (ok ⊥).2.1 (ok ⊥).2.2
  intro B a f sq aff hP hd
  obtain ⟨P,rfl⟩ := hP
  exact ⟨P,f,a,_,sq,isAffine_of_isAffineHom P.U.π,hd⟩

#print axioms fixed_family
end AbsoluteHodge.Bridge.Affine

