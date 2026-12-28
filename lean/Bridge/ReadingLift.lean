module
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers

/-! Matrix identities tested on one geometric fibre can be transported to
any algebraic leg and reflected through a cohomological isomorphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Reading
open AlgebraicGeometry CategoryTheory MonoidalCategory Matrix Module
open OAI.NumberTheory.Transcendence Cell MumfordTate

open Betti SFT
set_option maxHeartbeats 1900000
variable {S T : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ}
    {u : Sp ℂ ⟶ S} {v : Sp ℂ ⟶ T} {g : T ⟶ S}
    {X Y' : Cell (SFT S)} {Y : Cell (SFT T)} {i : ℤ}
    {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime] {M : Matrix I I ℚ_[p]}
    {x y : (Sp ℂ).pt ℂ} {a : u.pt x = s} {b : u.pt y = s}
    {c : v.pt x = t} {d : v.pt y = t}

def Carries (a : u.pt x = s) (b : u.pt y = s) (M : Matrix I I ℚ_[p])
    (w : I → X.HB s ℚ i) : Prop :=
  ∀ {Z : Cell (SchFT ℂ)} (f : Along Z X u),
    Expresses M (fun j => f.etLift p i a (w j)) (fun j => f.etLift p i b (w j))

variable {w : I → X.HB s ℚ i}

theorem Carries.pull (h : Carries a b M w) (f : Along Y X g)
    (e : v ≫ g = u) (r : g.pt t = s) (c : v.pt x = t) (d : v.pt y = t) :
    Carries c d M (fun j => f.pullB ℚ i r (w j)) := by
  intro Z l
  have m := h (l.comp' f u e)
  simp_rw [Along.etLift_comp' l f e p i c r,Along.etLift_comp' l f e p i d r] at m
  exact m

theorem Carries.map (h : Carries a b M w) (f : Y' ⟶ X) :
    Carries a b M (fun j => Cell.pullB s ℚ i f (w j)) := by
  intro Z l
  have m := h (l.rcomp f)
  simp_rw [Along.etLift_rcomp] at m
  exact m

theorem Carries.descend (f : Along Y X g) (hf : f.IsCart) (e : v ≫ g = u)
    (r : g.pt t = s)
    (h : Carries c d M (fun j => f.pullB ℚ i r (w j))) :
    Carries a b M w := by
  intro Z l
  have m := h (hf.lift l v e)
  simp_rw [← Along.etLift_comp' (hf.lift l v e) f e p i c r,
    ← Along.etLift_comp' (hf.lift l v e) f e p i d r,hf.lift_comp'] at m
  exact m

variable [ArtinKit] [DecidableEq I]

theorem Carries.test (h : Expresses M (fun j => (X.bc u).etLift p i a (w j))
    (fun j => (X.bc u).etLift p i b (w j))) : Carries a b M w := by
  intro Z f
  rw [← f.bc_fac]
  simp_rw [Along.etLift_lcomp]
  exact h.map _

theorem Carries.exists_matrix (a : u.pt x = s) (b : u.pt y = s)
    (p : ℕ) [Fact p.Prime] (hw : FormsBasis ℚ w) :
    ∃ N : GL I ℚ_[p], Carries a b N.val w := by
  refine ⟨_,Carries.test (FormsBasis.expresses
    (hw.map_bc ((X.isCart_bc u).isBC_etLift p i a))
    (hw.map_bc ((X.isCart_bc u).isBC_etLift p i b)))⟩

theorem Carries.unique (h : Carries a b M w) {N : Matrix I I ℚ_[p]}
    (k : Carries a b N w) (hw : FormsBasis ℚ w) : M = N :=
  (h (X.bc u)).unique (k (X.bc u))
    (hw.map_bc ((X.isCart_bc u).isBC_etLift p i b)).linearIndependent

theorem Carries.reflect (f : Y' ⟶ X) (hw : FormsBasis ℚ w)
    (hf : FormsBasis ℚ (fun j => Cell.pullB s ℚ i f (w j)))
    (h : Carries a b M (fun j => Cell.pullB s ℚ i f (w j))) : Carries a b M w := by
  obtain ⟨N,m⟩ := Carries.exists_matrix a b p hw
  rw [h.unique (m.map f) hf]
  exact m

#print axioms Carries.pull
#print axioms Carries.descend
#print axioms Carries.reflect
section
variable {R : Type} [CommRing R] {q : R →+* ℂ} {σ : ℂ ≃+* ℂ}
theorem before (h : ∀ x, σ (q x) = q x) :
    (Sp.map q).pt (Sp.pt σ.symm.toRingHom) = Sp.pt q := by
  rw [Sp.map_pt,Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext fun x => σ.symm_apply_eq.mpr (h x).symm)

theorem afterPt (q : R →+* ℂ) :
    (Sp.map q).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt q := by
  rw [Sp.map_pt,Sp.toRingHom_pt,RingHom.id_comp]

end
end AbsoluteHodge.Bridge.Affine.Reading
