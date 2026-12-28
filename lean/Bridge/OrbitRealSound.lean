module
public import Bridge.OrbitRealPanel
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-! The reindexing acts identically on the arithmetic and period matrices,
so it gives a monomorphism of panels. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems MatrixApprox

variable {W : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem renumber_comm {K : Type} [CommRing K] (e : I ≃ J) (T : Matrix I I K) :
    T * basisMap K e.symm = basisMap K e.symm * reindex e e T := by
  rw [msq_basisMap e.symm e.symm,← reindex_symm,Equiv.symm_apply_apply]

def renumberMap (X : Panel 2 W I) (e : I ≃ J) : (renumberPanel X e).Map X where
  β := basisMap ℚ e.symm
  dR := basisMap W.A e.symm
  ar s t r := by
    rw [basisMap_map]
    exact renumber_comm e (X.tr s t r).val
  comm s := by
    rw [basisMap_map,basisMap_map]
    exact renumber_comm e (X.P s).val
  morph s := by
    rw [basisMap_map]
    exact ⟨rat_permutation e,fun _ => Submodule.map_le_iff_le_comap.mpr le_rfl,
      fun _ => Submodule.map_le_iff_le_comap.mpr le_rfl⟩

theorem renumber_mono (X : Panel 2 W I) (e : I ≃ J) : (renumberMap X e).Mono := by
  change Function.Injective (basisMap ℚ e.symm).mulVec
  intro x y h
  rw [basisMap_mulVec_equiv,basisMap_mulVec_equiv,Equiv.symm_symm] at h
  funext j
  simpa using congrFun h (e.symm j)

theorem rowPanel_sound [HorizontalClosure] {X : Panel 2 W I} (h : X.Sound) (p : ℤ) :
    (rowPanel X p).Sound := by
  have hs : (shiftedDual X p).Sound :=
    (Panel.Sound.powers 2 W Unit 0).sum ((h.tensor (Panel.Sound.powers 2 W Unit p)).dual)
  exact Panel.Sound.mono _ (renumber_mono _ (rowNumbers I)) hs

end AbsoluteHodge.Bridge.Disk
