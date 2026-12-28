module
public import Bridge.OrbitReal
public import Bridge.QPSite
public import Bridge.CubicalBetti
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.FiberedOps

/-! Betti comparison for the underlying single cell of an arbitrary QP.
Total spaces above a path admit a continuous map to the geometric probe. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence
open scoped Common.Analytic
variable {R A : Type} [CommRing R] [TopologicalSpace A] (Y : QP R)
   (σ : Param R A) (s : R →+* ℂ)

def fiberRead (n : ℤ) :
    (Cell.single (asSFT Y)).HB (Sp.pt s) ℚ n ≃ₗ[ℚ] (Y.B s ℚ).slice n :=
  let f : C(Y.pt s,(asSFT Y).pt (Sp.pt s)) := ⟨_,(asSFTHomeo Y s).continuous⟩
  (Cell.singleB (Sp.pt s) ℚ n (asSFT Y)).trans
    ((LinearEquiv.ofBijective (Betti.pullH ℚ f n)
      (Betti.pullH_bijective ℚ f (asSFTHomeo Y s).isHomeomorph n)).trans
      (Cubical.bettiLinear (Y.pt s) ℚ n).symm)

theorem total_regular (hY : Y.Proj) (ρ : Param R unitInterval) :
    Betti.BettiRegular (Y.total ρ) := by
  obtain ⟨e,_⟩ := (hY.fibered ρ).trivialize 0
  have h : Betti.BettiRegular unitInterval := .convex (convex_Icc _ _)
  exact (h.prod (Cubical.regular (Y.pt (ρ 0)))).homeomorph e.symm

def schemeParam : C(A, (Sp R).pt ℂ) :=
  ⟨fun t => Sp.pt (σ t),Sp.continuous_pt σ.continuous⟩

theorem continuous_total_probe :
    Continuous (fun x : Y.space.total σ => (asSFTPt Y (σ x.1) x.2).val) := by
  apply (Y.space.continuous_iff_totalPlot σ _).mpr
  intro Z _ x
  have hc : Continuous (fun z : Z => Sp.pt (ContinuousMap.evalAlgHom ℂ ℂ z).toRingHom) :=
    Sp.continuous_pt_iff.mpr fun a => a.continuous
  apply ((Y.space.probe x.2).continuous_pt.comp hc).congr
  intro z
  exact (asSFTPt_map Y (σ.eval x.1) _ (Sch.plotEv ℂ z) (σ.ev x.1 z) x.2).symm

def toProbe : C(Y.total σ,(SFT.anProbe (schemeParam σ)).obj (asSFT Y)) where
  toFun x := ⟨((asSFTPt Y (σ x.1) x.2).val,x.1),(asSFTPt Y (σ x.1) x.2).property⟩
  continuous_toFun := ((continuous_total_probe Y σ).prodMk
    (Y.space.continuous_projTotal σ)).subtype_mk _

end AbsoluteHodge.Bridge.Disk
