module
public import Bridge.EtaleAction
public import Bridge.EtaleCompletion

/-! Transport on the original Betti groups, using all finite reductions of
the integral comparison and then extension to the fraction field. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
variable {k : Type} [Field k] [IsAlgClosed k]
    (σ τ : k →+* ℂ) (i : ℤ) (X : SchFT k) (hs : Smooth X.π) (hp : IsProjective X.π)
local notation "Z" => asQP X hs hp
local notation "D" => Cell.single X
local instance artin : ArtinKit := ArtinKit.assembled

def transport (R : Type) [CommRing R] [GalTag R] :
    (D).HB (Sp.pt σ) R i →ₗ[R] (D).HB (Sp.pt τ) R i :=
  (cellBetti X hs hp τ R i).toLinearMap.comp
    ((((Z).gal_linear (RingHom.id k) σ τ R).slice i).comp
      (cellBetti X hs hp σ R i).symm.toLinearMap)

theorem transport_cast (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [GalTag R] [GalTag S] (x) :
    transport σ τ i X hs hp S ((D).castB (Sp.pt σ) i R S x) =
      (D).castB (Sp.pt τ) i R S (transport σ τ i X hs hp R x) := by
  let y := (cellBetti X hs hp σ R i).symm x
  let u := (algebraMap R S).toAddMonoidHom
  have h : (cellBetti X hs hp σ S i).symm ((D).castB (Sp.pt σ) i R S x) =
      (Sing.bCoeff _ u).slice i y := by
    apply (cellBetti X hs hp σ S i).injective
    rw [LinearEquiv.apply_symm_apply, cellBetti_coeff]
    unfold y
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have e : ((Z).gal S (RingHom.id k) σ τ).slice i ((Sing.bCoeff _ u).slice i y) =
      (Sing.bCoeff _ u).slice i (((Z).gal R (RingHom.id k) σ τ).slice i y) :=
    Subtype.ext ((Z).bCoeff_gal (RingHom.id k) σ τ (algebraMap R S) y.val).symm
  change cellBetti X hs hp τ S i (((Z).gal S (RingHom.id k) σ τ).slice i
    ((cellBetti X hs hp σ S i).symm _)) = _
  rw [h]
  refine (congrArg (cellBetti X hs hp τ S i) e).trans ?_
  exact cellBetti_coeff X hs hp τ R i u _

theorem transport_EB (n : ℕ) [NeZero n] (z : (D).Het (ZMod n) i) :
    transport σ τ i X hs hp (ZMod n) ((D).EB (Sp.pt σ) (ZMod n) i z) =
      (D).EB (Sp.pt τ) (ZMod n) i z :=
  (congrArg (cellBetti X hs hp τ (ZMod n) i) (gal_EB σ τ n i X hs hp z)).trans
    ((cellBetti X hs hp τ (ZMod n) i).apply_symm_apply _)

variable (p : ℕ) [Fact p.Prime]

theorem transport_integral (x : (D).HB (Sp.pt σ) ℤ_[p] i) :
    (D).jspBETIsoZ (Sp.pt τ) p i (transport σ τ i X hs hp ℤ_[p] x) =
      (D).jspBETIsoZ (Sp.pt σ) p i x := by
  apply ((D).jspBETIsoZ_eq (Sp.pt τ) p i _ _).mpr
  intro n
  rw [← transport_cast σ τ i X hs hp ℤ_[p] (ZMod (p^n)), ← Cell.EB_jspBETIsoZ]
  exact (transport_EB σ τ i X hs hp (p^n) _).symm

theorem transport_padic (x : (D).HB (Sp.pt σ) ℚ_[p] i) :
    (D).jspBETIso (Sp.pt τ) p i (transport σ τ i X hs hp ℚ_[p] x) =
      (D).jspBETIso (Sp.pt σ) p i x := by
  induction x using ((D).isBaseChange_castB (Sp.pt σ) i ℤ_[p] ℚ_[p]).inductionOn with
  | tmul x =>
    rw [transport_cast, Cell.jspBETIso_toRat, Cell.jspBETIso_toRat, transport_integral]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul a x hx => rw [map_smul, map_smul, hx, map_smul]

theorem transport_rational (x : (D).HB (Sp.pt σ) ℚ i) :
    (D).jspBETIso (Sp.pt τ) p i
      (transport σ τ i X hs hp ℚ_[p] ((D).castB (Sp.pt σ) i ℚ ℚ_[p] x)) =
        (D).BET (Sp.pt σ) p i x :=
  (transport_padic σ τ i X hs hp p _).trans ((D).jspBETIso_castB _ _ _ x)

end AbsoluteHodge.Bridge
