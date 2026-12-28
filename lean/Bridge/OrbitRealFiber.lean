module
public import Bridge.OrbitRealCart
public import Bridge.HodgePreReverse

/-! Compare the Hodge filtration on a geometric mark with the actual
projective Betti slice. Work first over a field, then take the cartesian
fiber above the desired embedding of an arbitrary affine base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open scoped Common.Analytic

section Field
variable {K : Type} [Field K] (Y : QP K) (hY : Y.Proj) (s : K →+* ℂ)
    (A : Type) [CommRing A] (n : ℤ)
local notation "hs" => Y.smooth
local notation "hp" => (asSFT_projective Y hY)
local notation "U" => asQP (asSFT Y) hs hp

def compareModel : Y ≅ U := QP.isoMk (Sch.modelIso Y.space.model)

theorem compareModel_pt (x : Y.pt s) :
    asQPHomeo (asSFT Y) hs hp s ((compareModel Y hY).hom.pt s x) = fiberMap Y s x := rfl

theorem fiberK_model (v : ((U).B s A).slice n) :
    fiberK Y s A n (cellBetti (asSFT Y) hs hp s A n v) =
      (((compareModel Y hY).hom.B s A).slice n v) := by
  let := fiber_metrizable (asSFT Y) hs hp s
  let := fiber_slc (asSFT Y) hs hp s
  let a : C((asSFT Y).pt (Sp.pt s),(U).pt s) := ⟨_,(asQPHomeo (asSFT Y) hs hp s).symm.continuous⟩
  let q : C(Y.pt s,(U).pt s) := ((compareModel Y hY).hom.pt s).hom
  have he : a.comp (fiberMap Y s) = q := ContinuousMap.ext fun x =>
    (asQPHomeo (asSFT Y) hs hp s).symm_apply_apply _
  apply (Cubical.bettiLinear (Y.pt s) A n).injective
  rw [fiberK_read]
  simp only [cellBetti,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact (congrArg (Betti.pullH A (fiberMap Y s) n) (Cubical.bettiLinear_pull A a n v)).trans
    ((show Betti.pullH A (fiberMap Y s) n
        (Betti.pullH A a n (Cubical.bettiLinear ((U).pt s) A n v)) =
        Betti.pullH A q n (Cubical.bettiLinear ((U).pt s) A n v) by
      rw [← LinearMap.comp_apply,← Betti.pullH_comp,he]).trans (Cubical.bettiLinear_pull A q n v).symm)

include hY in
theorem fiberK_hodge (j : ℤ)
    (w : (Cell.single (asSFT Y)).HB (Sp.pt s) ℂ n) :
    w ∈ (Cell.single (asSFT Y)).F s n j ↔ (fiberK Y s ℂ n w).val ∈ (Y.MH s).F j := by
  obtain ⟨v,rfl⟩ := (cellBetti (asSFT Y) hs hp s ℂ n).surjective w
  rw [fiberK_model Y hY]
  let e := compareModel Y hY
  constructor
  · intro hv
    exact (QP.MH_pull e.hom s).f j (cell_mh (asSFT Y) hs hp s n j v hv)
  intro hv
  have h : e.inv.B s ℂ (e.hom.B s ℂ v.val) ∈ ((U).MH s).F j := (QP.MH_pull e.inv s).f j hv
  rw [QP.Hom.B_B,Iso.inv_hom_id,QP.Hom.B_id] at h
  exact mh_cell (asSFT Y) hs hp s n j v h
end Field

variable {R : Type} [CommRing R] (Y : QP R) (hY : Y.Proj) (s : R →+* ℂ) (n : ℤ)
    {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℚ ((Cell.single (asSFT Y)).HB (Sp.pt s) ℚ n))
    {M : Groups.MHS I}

include hY in
theorem geometric_hodge_iff (hm : FitsMHS (Sp.pt s) b M) (j : ℤ) (x : I → ℂ) :
    x ∈ M.F j ↔ (fiberK Y s ℂ n (betti b x)).val ∈ (Y.MH s).F j := by
  have e := (hm (RingHom.id ℂ) (actualFiber Y s) (actualFiber_point s)
    (actualFiber_cart Y s)).2 j
  rw [e,Submodule.mem_comap,LinearMap.comp_apply,
    fiberK_hodge _ (hY.bc s),fiberK_cart]
  rfl

end AbsoluteHodge.Bridge.Disk
