module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.ProofFleet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP

/-! A criterion for the canonical Galois comparison at finite coefficients.
A zigzag records its graph on single objects. Objectwise quasi-isomorphisms
give isomorphisms on arbitrary diagrams by cell induction. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.EtaleFlight
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Theory Et

variable {k : Type} [Field k] {T U V : Theory (QP k)}

abbrev Relation (T U : Theory (QP k)) :=
  ∀ X : QP k, (T.obj X).H → (U.obj X).H → Prop

def Zigzag (T U : Theory (QP k)) (L : Relation T U) : Prop :=
  ∃ p : Pass T U, Connect T U p ∧ ∀ X a b, L X a b ↔ p (.of X) a = b

namespace Zigzag

variable {L : Relation T U} {M : Relation U V}

theorem direct (f : T.Hom U) (ht : NN T) (hu : NN U)
    (hf : ∀ X, (f.app X).QI) :
    Zigzag T U (fun X a b => (f.app X).H a = b) :=
  ⟨f.pass, .direct f ht hu (fun D => f.eval_qi D (fun _ => hf _)), fun _ _ _ => Iff.rfl⟩

theorem symm (h : Zigzag T U L) : Zigzag U T (fun X b a => L X a b) := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨p.inv hp.iso, hp.inv hp.iso, fun X b a => ?_⟩
  change L X a b ↔ _
  rw [e, Pass.inv_eq_iff, eq_comm]

theorem trans (h : Zigzag T U L) (g : Zigzag U V M) :
    Zigzag T V (fun X a c => ∃ b, L X a b ∧ M X b c) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := g
  refine ⟨q.comp p, hq.comp hp, fun X a c => ?_⟩
  simp only [e,d,Pass.comp_apply,exists_eq_left']

theorem congr {L' : Relation T U} (h : Zigzag T U L) (e : ∀ X a b, L X a b ↔ L' X a b) :
    Zigzag T U L' := by
  obtain ⟨p,hp,d⟩ := h
  exact ⟨p,hp,fun X a b => (e X a b).symm.trans (d X a b)⟩

theorem cospan (f : T.Hom V) (g : U.Hom V) (ht : NN T) (hu : NN U) (hv : NN V)
    (hf : ∀ X, (f.app X).QI) (hg : ∀ X, (g.app X).QI) :
    Zigzag T U (fun X a b => (f.app X).H a = (g.app X).H b) := by
  refine ((direct f ht hv hf).trans (direct g hu hv hg).symm).congr ?_
  intro X a b
  exact ⟨fun ⟨_,e,d⟩ => e.trans d.symm, fun e => ⟨_,e,rfl⟩⟩

end Zigzag

abbrev singular (A : Type) [AddCommGroup A] (σ : k →+* ℂ) : Theory (QP k) :=
  (Sing A).pre (QP.ptFunctor σ)

theorem singular_nn (A : Type) [AddCommGroup A] (σ : k →+* ℂ) :
    NN (singular A σ) := (snow A σ).ge

variable {A : Type} [CommRing A] [Finite A] {σ τ : k →+* ℂ}

omit [Finite A] in
theorem flight {p : Pass (singular A σ) (singular A τ)}
    (h : Connect (singular A σ) (singular A τ) p)
    (hc : ∀ (X : QP k) (a : A),
      p (.of X) (Sing.bCnst (X.pt σ) A a) = Sing.bCnst (X.pt τ) A a) :
    Cloud.Flight (snow A σ) (snow A τ) p := by
  apply flight_of_connect h
  intro X a
  rw [snow_cl, snow_cl]
  exact hc X a

variable [IsAlgClosed k]

theorem forced {p : Pass (singular A σ) (singular A τ)}
    (h : Connect (singular A σ) (singular A τ) p)
    (hc : ∀ (X : QP k) (a : A),
      p (.of X) (Sing.bCnst (X.pt σ) A a) = Sing.bCnst (X.pt τ) A a) :
    p = (fun D => D.gal A (RingHom.id k) σ τ) := by
  have other : Cloud.Flight (snow A σ) (snow A τ)
      (fun D => D.gal A (RingHom.id k) σ τ) :=
    flight (Dia.connect_gal (RingHom.id k) σ τ A)
      (fun X a => Dia.gal_bCnst (RingHom.id k) σ τ X A a)
  exact (((storm k).climate A).forced σ τ (flight h hc)).trans
    (((storm k).climate A).forced σ τ other).symm

variable {L : Relation (singular A σ) (singular A τ)}

theorem Zigzag.gal_iff (h : Zigzag (singular A σ) (singular A τ) L)
    (hc : ∀ (X : QP k) (a : A),
      L X (Sing.bCnst (X.pt σ) A a) (Sing.bCnst (X.pt τ) A a))
    (X : QP k) (x : X.B σ A) (y : X.B τ A) :
    L X x y ↔ X.gal A (RingHom.id k) σ τ x = y := by
  obtain ⟨p,hp,e⟩ := h
  have eq := forced hp (fun X a => (e X _ _).mp (hc X a))
  rw [e, eq]

theorem Zigzag.gal_bc_iff (h : Zigzag (singular A σ) (singular A τ) L)
    (hc : ∀ (X : QP k) (a : A),
      L X (Sing.bCnst (X.pt σ) A a) (Sing.bCnst (X.pt τ) A a))
    {R : Type} [CommRing R] (r : R →+* k) (X : QP R)
    (x : X.B (σ.comp r) A) (y : X.B (τ.comp r) A) :
    L (X.bc r) x y ↔ X.gal A r σ τ x = y := by
  rw [h.gal_iff hc]
  exact Iff.of_eq (congrArg (fun f => f x = y)
    (Dia.gal_bc (Dia.of X) σ τ A r (RingHom.id k)))

end AbsoluteHodge.Bridge.EtaleFlight
