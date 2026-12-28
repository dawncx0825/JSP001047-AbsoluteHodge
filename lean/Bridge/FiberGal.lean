module
public import Bridge.EtalePadic
public import Bridge.Galois

/-! A pullback on a geometric fiber changes the embedding by the inverse. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate OAI.NumberTheory.Transcendence
variable {K : Type} [Field K] (Z : QP K) (b : K →+* Qbar)
    (A : Type) [CommRing A] [GalTag A]
local notation "q" => qbarComplex.toRingHom

theorem reverse_gact {g : GalAbs ℚ} (hg : g ∈ fixer b)
    (e : (arch g.symm.toAlgHom.toRingHom).comp b = arch b) :
    Z.galAt A b (arch g.symm.toAlgHom.toRingHom) q e (b := arch b) rfl = Z.gact b A g := by
  let t := arch g.symm.toAlgHom.toRingHom
  have hi : g⁻¹ ∈ fixer b := (fixer b).inv_mem hg
  have h := (mem_fixer b g).mp hg
  have k := (mem_fixer b g⁻¹).mp hi
  have l : move (g⁻¹*g) b = b := by rw [inv_mul_cancel]; rfl
  ext x
  apply (Z.galAt_bijective b q t (a := arch b) rfl e A).injective
  refine (Z.galAt_inverse b t q e (b := arch b) rfl A x).trans ?_
  have u := passage_comp (.of Z) A h k l x
  rw [passage_fixed _ _ hg, passage_fixed _ _ hi,
    passage_fixed _ _ ((mem_fixer b _).mpr l), inv_mul_cancel, Dia.gact_one] at u
  rw [show Z.galAt A b q t (a := arch b) rfl e = Z.gact b A g⁻¹ from Z.galAt_eq_gact A b hi]
  exact u.symm

variable {L : Type} [Field L] [IsAlgClosed L] (r : K →+* L)
    (Y : SchFT L) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (f : asQP Y hs hp ⟶ Z.bc r) (t t' : L →+* ℂ) (i : ℤ) (p : ℕ) [Fact p.Prime]
local instance artinFiber : ArtinKit := ArtinKit.assembled
local notation "D" => Cell.single Y
local notation "P" => ℚ_[p]

def fiberMap : (Z.B (t.comp r) P).slice i →ₗ[P] (D).ET p i :=
  ((D).jspBETIso (Sp.pt t) p i).toLinearMap.comp
    ((cellBetti Y hs hp t P i).toLinearMap.comp
      ((Sing.bPull_linear (f.pt t).hom.continuous P P).slice i))

theorem fiberMap_gal (x : (Z.B (t.comp r) P).slice i) :
    fiberMap Z r Y hs hp f t' i p ((Z.gal P r t t').slice i x) =
      fiberMap Z r Y hs hp f t i p x := by
  let y := (Sing.bPull (f.pt t).hom.continuous P).slice i x
  have h : (Sing.bPull (f.pt t').hom.continuous P).slice i ((Z.gal P r t t').slice i x) =
      ((asQP Y hs hp).gal P (.id L) t t').slice i y :=
    Subtype.ext (QP.gal_B (RingHom.id L) t t' P f x.val).symm
  have he := transport_padic t t' i Y hs hp p (cellBetti Y hs hp t P i y)
  unfold transport at he
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at he
  exact (congrArg (fun z => (D).jspBETIso (Sp.pt t') p i (cellBetti Y hs hp t' P i z)) h).trans he

end AbsoluteHodge.Bridge
