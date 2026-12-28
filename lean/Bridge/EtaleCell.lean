module
public import Bridge.Cell
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-! Comparison on the original geometric étale cohomology at finite coefficients.
Both embeddings use one source complex. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] (X : SchFT K) (hs : Smooth X.π)
    (hp : IsProjective X.π) (s : K →+* ℂ) (A : Type) [CommRing A] (i : ℤ)
local notation "Z" => asQP X hs hp

def etaleMap : (Et.cochain A X.X).Hom (Cubical.constant ((Z).pt s) A).Rsections :=
  (Betti.sheafPull A (⟨asQPHomeo X hs hp s,(asQPHomeo X hs hp s).continuous⟩ :
    C((Z).pt s, X.pt (Sp.pt s)))).comp (Arch.relCompare X.π (Sp.pt s) A)

theorem etaleMap_unit [EtaleAnFacts] :
    (etaleMap X hs hp s A).comp (Et.augMap X.X A) =
      Betti.coeffUnit (TopSite ((Z).pt s)) (Cx.single 0 A) := by
  unfold etaleMap
  rw [Cx.Hom.comp_assoc, Arch.relCompare_unit]
  exact (Betti.coeffUnit_nat _ (.id (Cx.single 0 A))).trans (Cx.Hom.comp_id _)

theorem cubical_EB [ZigComparison] (x : (Cell.single X).Het A i) :
    Cubical.equiv ((Z).pt s) A i ((cellBetti X hs hp s A i).symm
      ((Cell.single X).EB (Sp.pt s) A i x)) =
    (etaleMap X hs hp s A).H i (Cell.singleEX (SFT.forget _) A i X x) := by
  let := fiber_metrizable X hs hp s
  let := fiber_slc X hs hp s
  let z := Cell.singleEX (SFT.forget _) A i X x
  let v := (cellBetti X hs hp s A i).symm ((Cell.single X).EB (Sp.pt s) A i x)
  have e : Cubical.betti (X.pt (Sp.pt s)) A i (bettiHomeo X hs hp s A i v) =
      Arch.EB X.π (Sp.pt s) A i z := by
    rw [Cell.EB_singleEX]
    have a := congrArg (Cell.singleB (Sp.pt s) A i X)
      ((cellBetti X hs hp s A i).apply_symm_apply ((Cell.single X).EB (Sp.pt s) A i x))
    change Cell.singleB (Sp.pt s) A i X (cellBetti X hs hp s A i v) = _ at a
    simp only [cellBetti, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      bettiHomeoLinear_apply] at a
    exact a
  have ha := (fiber_regular X hs hp s).bijective_shBet.injective
    ((Cubical.betti_apply _ _ _ _).symm.trans (e.trans (Arch.EB_apply _ _ _ _ _)))
  let f : C((Z).pt s, X.pt (Sp.pt s)) := ⟨asQPHomeo X hs hp s,(asQPHomeo X hs hp s).continuous⟩
  have h := Cubical.equiv_pull (M := A) f i (bettiHomeo X hs hp s A i v)
  rw [ha] at h
  have he : (Sing.bPull f.continuous A).slice i (bettiHomeo X hs hp s A i v) = v :=
    (bettiHomeo_symm_apply X hs hp s A i _).symm.trans ((bettiHomeo X hs hp s A i).symm_apply_apply v)
  rw [he] at h
  rw [etaleMap,Cx.Hom.comp_H]
  exact h

end AbsoluteHodge.Bridge
