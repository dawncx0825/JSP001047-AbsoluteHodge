module
public import Bridge.Periods
public import OAI.NumberTheory.Transcendence.Geo.Kahler.PureHol
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Scheme
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
public import OAI.NumberTheory.Transcendence.Geo.Analytic.HolToSmooth
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDerived

/-! Opposed holomorphic cuts on the original cubical coordinates. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SmoothPeriod
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open OAI.NumberTheory.Transcendence
open Analytic TopologicalSpace Opposite
variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [CompactSpace X]
    [MetrizableSpace X] [StronglyLocallyContractibleSpace X]

def inCut (p : ℤ) {i : ℤ} (x : (Sing.Betti X ℂ).slice i) : Prop :=
  ∃ y, ((holo X).cut p).ι.rg.H i y = (holoUnit X).rg.H i (Cubical.equiv X ℂ i x)

set_option maxHeartbeats 1500000 in
theorem hol_parts (τ : Kahler.KForm X) (i p q : ℤ) (h : p+q=i+1)
    (x : (Sing.Betti X ℂ).slice i) :
    ∃ u v : (Sing.Betti X ℂ).slice i,
      inCut p u ∧ inCut q v ∧ x = u + (Sing.bCoeff X (starRingEnd ℂ).toAddMonoidHom).slice i v := by
  let : FilteredComparison := FilteredComparison.assembled
  have full := (Kahler.pure_hol X τ).bijective i p q (by omega)
  let C := Cubical.equiv X ℂ i
  let A := Form.augment X
  obtain ⟨⟨y,z⟩,E⟩ := full.surjective (A.H i (C x))
  have onto : Function.Surjective ((holoUnit X).rg.H i) :=
    ((Form.holConst_qiso X).rg i).surjective
  obtain ⟨a,ha⟩ := onto (((holo X).cut p).ι.rg.H i y)
  obtain ⟨b,hb⟩ := onto (((holo X).cut q).ι.rg.H i z)
  obtain ⟨u,rfl⟩ := C.surjective a
  obtain ⟨v,rfl⟩ := C.surjective b
  refine ⟨u,v,⟨y,ha.symm⟩,⟨z,hb.symm⟩,?_⟩
  apply C.injective
  apply ((Form.shConst_qiso X).rg i).injective
  change A.H i (C x) = A.H i (C (_ + _))
  change (Form.shOfHol X).cxHom.rg.H i (((holo X).cut p).ι.rg.H i y) +
      Form.shBar.cxHom.rg.H i ((Form.shOfHol X).cxHom.rg.H i
        (((holo X).cut q).ι.rg.H i z)) = _ at E
  rw [← ha, ← hb] at E
  have map (u) : (Form.shOfHol X).cxHom.rg.H i ((holoUnit X).rg.H i (C u)) =
      A.H i (C u) := by
    rw [← CxSh.Hom.rg_arrow]
    have e := congrArg (fun f => Cx.Hom.H f i) (Form.derivedOfHol_augment X)
    rw [Cx.Hom.comp_H] at e
    exact DFunLike.congr_fun e (C u)
  rw [map,map] at E
  rw [← E, map_add, map_add]
  apply congrArg (_ + ·)
  dsimp only [C]
  rw [Cubical.equiv_coeff, ← CxSh.Hom.rg_arrow]
  let q := (Coeffs.Hom.const topSites (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).app (TopCat.of X)
  change _ = A.H i (q.rg.H i (C v))
  rw [← CxSh.Hom.rg_arrow q]
  exact Cubical.squareH (Form.augment_bar X) i (C v)

end AbsoluteHodge.Bridge.SmoothPeriod
