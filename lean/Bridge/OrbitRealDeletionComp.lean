module
public import Bridge.OrbitRealDeletion

/-! Functoriality of borderline restriction through a sequence of
open immersions. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Ambient
open AlgebraicGeometry CategoryTheory SFT Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Betti WeakLefschetz

variable {S : Scheme.{0}} {X Y U : SFT S} {s : S.pt ℂ} {n : ℤ}
    {I : X.X.IdealSheafData}

theorem iso_bij (u : U ⟶ X) [IsIso u] (i : ℤ) :
    Function.Bijective (pullH ℚ (u.an s) i) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨pullH ℚ ((inv u).an s) i,fun x => ?_,fun x => ?_⟩
  · rw [← pullH_comp_apply,← comp_an,IsIso.inv_hom_id,id_an,pullH_id];rfl
  · rw [← pullH_comp_apply,← comp_an,IsIso.hom_inv_id,id_an,pullH_id];rfl

theorem Injects.iso (u : U ⟶ X) [IsIso u.hom] : Injects s n I u := by
  have := isIso_of_hom u
  have := (u.isPullback_closedSub I).isIso_fst_of_isIso
  have := isIso_of_hom (u.closedSub _ I le_rfl)
  exact (relPullH_bijective ℚ _ _ _ _ _ (iso_bij _) (iso_bij _) _).injective

theorem Injects.comp {v : Y ⟶ X} {u : U ⟶ Y}
    (hv : Injects s n I v) (hu : Injects s n (I.comap v.hom) u) :
    Injects s n I (u ≫ v) := by
  let J := (I.comap v.hom).comap u.hom
  have h : I.comap (u ≫ v).hom = J := by rw [comp_hom,comap_comp]
  have aux (K : U.X.IdealSheafData) (e : I.comap (u ≫ v).hom = K) :
      Function.Injective (relPullH ℚ _ _ _ _
        (an_comm s ((u ≫ v).closedSub_imm K I e.le).symm) (n+1)) := by
    have hh := e.symm.trans h
    revert e
    rw [hh]
    intro e x y eq
    apply hv
    apply hu
    rw [relPullH_comp_apply,relPullH_comp_apply]
    simpa only [← comp_an,closedSub_comp] using eq
  exact aux _ rfl

end AbsoluteHodge.Bridge.Disk.Ambient
