module
public import Bridge.EtaleFlight

/-! Comparing the two fibers by a common cohomology class. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.EtaleFlight
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Theory Et

variable {k : Type} [Field k] {A : Type} [CommRing A]
    {σ τ : k →+* ℂ} {E U V : Theory (QP k)}

def common {T S : Theory (QP k)} (L : Relation T E) (M : Relation S E) :
    Relation T S := fun X a b => ∃ z, L X a z ∧ M X b z

theorem Zigzag.common {T S : Theory (QP k)} {L : Relation T E} {M : Relation S E}
    (left : Zigzag T E L) (right : Zigzag S E M) :
    Zigzag T S (EtaleFlight.common L M) :=
  left.trans right.symm

/-- Nonnegative theories with one objectwise quasi-isomorphism from each side. -/
structure Comparison (A : Type) [CommRing A] (σ : k →+* ℂ) (E : Theory (QP k)) where
  target : Theory (QP k)
  nonneg : NN target
  sing : (singular A σ).Hom target
  source : E.Hom target
  sing_qi (X) : (sing.app X).QI
  source_qi (X) : (source.app X).QI

namespace Comparison

def matchesClass (c : Comparison A σ E) : Relation (singular A σ) E :=
  fun X a z => (c.sing.app X).H a = (c.source.app X).H z

theorem zigzag (c : Comparison A σ E) (he : NN E) :
    Zigzag (singular A σ) E c.matchesClass :=
  Zigzag.cospan _ _ (singular_nn A σ) he c.nonneg c.sing_qi c.source_qi

variable [IsAlgClosed k] [Finite A]
    (c : Comparison A σ E) (d : Comparison A τ E)
    (he : NN E)
    (hc : ∀ X (a : A), ∃ z,
      c.matchesClass X (Sing.bCnst (X.pt σ) A a) z ∧
      d.matchesClass X (Sing.bCnst (X.pt τ) A a) z)

include he hc

theorem gal_iff {R : Type} [CommRing R] (r : R →+* k) (X : QP R)
    (x : X.B (σ.comp r) A) (y : X.B (τ.comp r) A) :
    X.gal A r σ τ x = y ↔
      ∃ z, c.matchesClass (X.bc r) x z ∧ d.matchesClass (X.bc r) y z :=
  (((c.zigzag he).common (d.zigzag he)).gal_bc_iff hc r X x y).symm

theorem gal_slice_iff {R : Type} [CommRing R] (r : R →+* k) (X : QP R) (i : ℤ)
    (x : (X.B (σ.comp r) A).slice i) (y : (X.B (τ.comp r) A).slice i) :
    (X.gal A r σ τ).slice i x = y ↔
      ∃ z : (E.obj (X.bc r)).Hi i,
        (c.sing.app (X.bc r)).Hi i x = (c.source.app (X.bc r)).Hi i z ∧
        (d.sing.app (X.bc r)).Hi i y = (d.source.app (X.bc r)).Hi i z := by
  rw [← Subtype.val_inj]
  change X.gal A r σ τ x.val = y.val ↔ _
  rw [gal_iff c d he hc]
  constructor
  · rintro ⟨z,hx,hy⟩
    refine ⟨⟨_,(E.obj (X.bc r)).H.deg_part i z⟩,Subtype.ext ?_,Subtype.ext ?_⟩
    · exact ((DG.mem_slice.mp ((c.sing.app (X.bc r)).Hi i x).property).eq.symm.trans
        (congrArg _ hx)).trans ((c.source.app (X.bc r)).H.part_apply₀ i z)
    · exact ((DG.mem_slice.mp ((d.sing.app (X.bc r)).Hi i y).property).eq.symm.trans
        (congrArg _ hy)).trans ((d.source.app (X.bc r)).H.part_apply₀ i z)
  · rintro ⟨z,hx,hy⟩
    exact ⟨z.val,congrArg Subtype.val hx,congrArg Subtype.val hy⟩

end Comparison
end AbsoluteHodge.Bridge.EtaleFlight
