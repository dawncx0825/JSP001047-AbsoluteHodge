module
public import Bridge.OrbitRealProbe

/-! Simplicial cohomology of the probe restricts, under the comparison,
to a parallel class for cubical cohomology. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence
open scoped Common.Analytic
variable {R : Type} [CommRing R] (Y : QP R) (σ : Param R unitInterval) (n : ℤ)

def fiberMap (s : R →+* ℂ) : C(Y.pt s,(asSFT Y).pt (Sp.pt s)) :=
  ⟨_,(asSFTHomeo Y s).continuous⟩

def probeRead :
    (Cell.single (asSFT Y)).probeB (schemeParam σ) ℚ n →ₗ[ℚ] Betti.cohom ℚ (Y.total σ) n :=
  (Betti.pullH ℚ (toProbe Y σ) n).comp
    (Cell.singleS (SFT.anProbe (schemeParam σ)) ℚ n (asSFT Y)).toLinearMap

def includeFiber (t : unitInterval) : C(Y.pt (σ t),Y.total σ) :=
  ⟨_,Y.space.continuous_incl σ t⟩

theorem read_single (s : R →+* ℂ)
    (w : (Cell.single (asSFT Y)).HB (Sp.pt s) ℚ n) :
    Cubical.bettiLinear (Y.pt s) ℚ n (fiberRead Y s n w) =
      Betti.pullH ℚ (fiberMap Y s) n (Cell.singleB (Sp.pt s) ℚ n (asSFT Y) w) := by
  unfold fiberRead
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem read_evaluation (t : unitInterval)
    (w : (Cell.single (asSFT Y)).probeB (schemeParam σ) ℚ n) :
    Cubical.bettiLinear (Y.pt (σ t)) ℚ n
        (fiberRead Y (σ t) n ((Cell.single (asSFT Y)).evB ℚ n (schemeParam σ) t rfl w)) =
      Betti.pullH ℚ (includeFiber Y σ t) n (probeRead Y σ n w) := by
  erw [read_single Y n (σ t)]
  let T := Functor.whiskerLeft (SFT.anOver (Sp R)) (Betti.SpaceOver.ev (schemeParam σ) t rfl)
  have e : Cell.singleB (Sp.pt (σ t)) ℚ n (asSFT Y)
      ((Cell.single (asSFT Y)).evB ℚ n (schemeParam σ) t rfl w) =
      Betti.pullH ℚ (T.app (asSFT Y)).hom n
        (Cell.singleS (SFT.anProbe (schemeParam σ)) ℚ n (asSFT Y) w) :=
    Cell.singleS_natS (SFT.anFunctor (Sp.pt (σ t))) ℚ _ w
  erw [e,← LinearMap.comp_apply,← Betti.pullH_comp]
  unfold probeRead
  rw [LinearMap.comp_apply,← LinearMap.comp_apply,← Betti.pullH_comp]
  rfl

theorem motion_evaluation (hY : Y.Proj)
    (w : (Cell.single (asSFT Y)).probeB (schemeParam σ) ℚ n)
    {s t : unitInterval} (p : PathQ s t) :
    ((hY.woven.threaded σ).motionQ ℚ p).slice n
      (fiberRead Y (σ s) n ((Cell.single (asSFT Y)).evB ℚ n (schemeParam σ) s rfl w)) =
    fiberRead Y (σ t) n ((Cell.single (asSFT Y)).evB ℚ n (schemeParam σ) t rfl w) := by
  have := (total_regular Y hY σ).metrizable
  have := (total_regular Y hY σ).slc
  let v := (Cubical.bettiLinear (Y.total σ) ℚ n).symm (probeRead Y σ n w)
  have ev (u : unitInterval) :
      fiberRead Y (σ u) n ((Cell.single (asSFT Y)).evB ℚ n (schemeParam σ) u rfl w) =
        (Y.toFiber σ ℚ u).slice n v := by
    apply (Cubical.bettiLinear (Y.pt (σ u)) ℚ n).injective
    rw [read_evaluation]
    exact ((Cubical.bettiLinear_pull ℚ (includeFiber Y σ u) n v).trans
      (congrArg _ (LinearEquiv.apply_symm_apply _ _))).symm
  rw [ev,ev]
  exact Subtype.ext ((hY.woven.threaded σ).motionQ_toFiber ℚ p v.val)

end AbsoluteHodge.Bridge.Disk
