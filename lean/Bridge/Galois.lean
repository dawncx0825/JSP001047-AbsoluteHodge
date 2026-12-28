module
public import Bridge.Embedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt

/-! The Galois groupoid on algebraic base points. Endpoint equalities
are retained even when an automorphism moves the chosen point. -/
@[expose] public section
noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn Module Filter Sing
open scoped Topology

variable {R : Type} [CommRing R] (D : Dia (QP R)) (A : Type) [CommRing A] [GalTag A]
    {b c d : R →+* Qbar} {s t : GalAbs ℚ}

abbrev move (g : GalAbs ℚ) (a : R →+* Qbar) := g.toAlgHom.toRingHom.comp a

def passage (h : move s b = c) :=
  D.galAt A b qbarComplex.toRingHom (arch s.toAlgHom.toRingHom)
    (a := arch b) rfl (congrArg arch h)

theorem passage_comp (h : move s b = c) (k : move t c = d)
    (l : move (t*s) b = d) (x) :
    passage D A k (passage D A h x) = passage D A l x := by
  subst c d
  change D.gal A (s.toAlgHom.toRingHom.comp b) qbarComplex.toRingHom
    (arch t.toAlgHom.toRingHom)
    (D.gal A b qbarComplex.toRingHom (arch s.toAlgHom.toRingHom) x) =
    D.gal A b qbarComplex.toRingHom (arch (t*s).toAlgHom.toRingHom) x
  rw [D.gal_extend b s.toAlgHom.toRingHom]
  exact D.gal_gal b qbarComplex.toRingHom (arch s.toAlgHom.toRingHom)
    (arch (t*s).toAlgHom.toRingHom) A x

theorem passage_fixed (h : s ∈ fixer b) :
    passage D A ((mem_fixer b s).mp h : move s b = b) = D.gact b A s :=
  D.galAt_eq_gact A b h

theorem move_conj (h : move s b = c) (ht : t ∈ fixer c) :
    s⁻¹ * t * s ∈ fixer b := by
  subst c
  rw [mem_fixer]
  ext x
  change s.symm (t (s (b x))) = b x
  apply s.injective
  rw [s.apply_symm_apply]
  exact DFunLike.congr_fun ((mem_fixer ..).mp ht) x

theorem passage_congr (h : move s b = c) (k : move t b = c) (e : s = t) :
    passage D A h = passage D A k := by subst t; rfl

theorem passage_square (h : move s b = c) (ht : t ∈ fixer c) (x) :
    D.gact c A t (passage D A h x) =
      passage D A h (D.gact b A (s⁻¹*t*s) x) := by
  have k := (mem_fixer ..).mp ht
  have u := (mem_fixer ..).mp (move_conj h ht)
  have l : move (t*s) b = c := (congrArg (move t) h).trans k
  have e : s * (s⁻¹*t*s) = t*s := by group
  rw [← passage_fixed D A ht, ← passage_fixed D A (move_conj h ht),
    passage_comp D A h k l, passage_comp D A u h (e.symm ▸ l)]
  exact congrArg (fun f : ((D.pt (arch b)).B A).Hom ((D.pt (arch c)).B A) => f x)
    (passage_congr D A l _ e.symm)

end AbsoluteHodge.Bridge
