module
public import Bridge.EtaleMatch

/-! At every finite cyclic level the Plate action agrees with changing the
Betti embedding while holding the original étale class fixed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open CategoryTheory AlgebraicGeometry Opposite
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open EtaleFlight EtaleArch

variable {k : Type} [Field k] [IsAlgClosed k]
    (σ τ : k →+* ℂ) (n : ℕ) [NeZero n] (i : ℤ)
local notation "A" => ZMod n

theorem gal_of_common (X : QP k) (x : (X.B σ A).slice i) (y : (X.B τ A).slice i)
    (w : ((source k A).obj (op X)).H i)
    (hx : Cubical.equiv (X.pt σ) A i x = ((comparison σ A).app (op X)).H i w)
    (hy : Cubical.equiv (X.pt τ) A i y = ((comparison τ A).app (op X)).H i w) :
    (X.gal A (RingHom.id k) σ τ).slice i x = y := by
  obtain ⟨M⟩ := exists_model σ n
  obtain ⟨z,rfl⟩ := (M.qi (op X) i).surjective w
  have hn : OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.NN (totalTheory M.G) :=
    fun Z => total_ge (M.ge Z)
  have h := ((M.cospan σ).zigzag hn).common ((M.cospan τ).zigzag hn)
  exact Subtype.ext ((h.gal_iff (M.units σ τ) X x.val y.val).mp
    ⟨_,M.match_slice σ X i x z hx, M.match_slice τ X i y z hy⟩)

section
variable (X : SchFT k) (hs : Smooth X.π) (hp : IsProjective X.π)
local notation "Z" => asQP X hs hp

theorem gal_EB (x : (Cell.single X).Het A i) :
    ((Z).gal A (RingHom.id k) σ τ).slice i
      ((cellBetti X hs hp σ A i).symm ((Cell.single X).EB (Sp.pt σ) A i x)) =
      (cellBetti X hs hp τ A i).symm ((Cell.single X).EB (Sp.pt τ) A i x) := by
  let : ArtinKit := ArtinKit.assembled
  let z := Cell.singleEX (SFT.forget _) A i X x
  exact gal_of_common σ τ n i (Z) _ _ ((recover A X hs hp).H i z)
    ((cubical_EB X hs hp σ A i x).trans (comparison_recover_H σ X hs hp A i z).symm)
    ((cubical_EB X hs hp τ A i x).trans (comparison_recover_H τ X hs hp A i z).symm)

end
end AbsoluteHodge.Bridge
