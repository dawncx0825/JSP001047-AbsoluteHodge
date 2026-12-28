module
public import Bridge.OrbitRealBasis
public import Bridge.ObsPairing

/-! A geometric marking of a smooth projective family supplies the
polarization and the Hodge coordinate of the given rational class. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence MumfordTate.Spec
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open scoped Common.Analytic Matrix

variable {R : Type} [CommRing R] (Y : QP R) (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    (s : R →+* ℂ) (p : ℕ) {I : Type} [Fintype I] [DecidableEq I]

include hY hd in
theorem pure_coords (e : (Y.B s ℂ).slice (2*(p:ℤ)) ≃ₗ[ℂ] (I → ℂ))
    (he : ∀ v, e (conjugate Y s (2*(p:ℤ)) v) = star (e v)) :
    ∃ B : Pairing I, B.Pure
      (fun j => (cutF Y s (2*(p:ℤ)) ((p:ℤ)+j)).map e.toLinearMap) := by
  obtain ⟨J,hJ,i,hi⟩ := hY.exists_closed
  let := Fintype.ofFinite J
  have : Mono i.hom := (Sch.mono_scheme_iff _).mp inferInstance
  have : CompactSpace (Y.space.pt s) := Y.space.compactSpace_pt_of_universallyClosed _
  let L := frameWeyl Y hY hd s (i.hom.fs _) p e
  obtain ⟨A,hA,hL⟩ := real_matrix L (frameWeyl_real Y hY hd s (i.hom.fs _) p e he)
  have h := pure_slice Y hY hd s (i.hom.fs _) p e he A hA hL
  have hs : A.IsSymm := by
    apply ObsGeom.symm_of
    intro x y
    rw [hL,hL,add_comm]
  refine ⟨_,ObsGeom.mk_pure h hs p ?_ ?_⟩
  · refine eq_top_iff.mpr (fun x _ => (Submodule.mem_map_equiv _).mpr ?_)
    change (e.symm x).val ∈ (Y.MH s).F ((p:ℤ) + -p)
    rw [add_neg_cancel,(Y.MH_bounds s).f_top]
    exact trivial
  · refine eq_bot_iff.mpr ?_
    intro x hx
    change x = 0
    apply e.symm.injective
    rw [map_zero]
    exact Subtype.ext ((Y.MH_bounds s).f_bot (show 2*(p:ℤ) < p + ((p:ℤ)+1) by omega)
      (DG.mem_slice.mp (e.symm x).property) ((Submodule.mem_map_equiv _).mp hx))

section Hall
variable {W : Hall} {Z : QP W.A} (hZ : Z.Proj) {p : ℕ}
    (m : Marking W I (Cell.single (asSFT Z)) (2*(p:ℤ)))
    {X : HodgeSystem 2 W I} (hm : m.DefinesRail X)

include hm hZ in
theorem geometric_pure (hz : Z.Dim d) :
    ∃ B : Pairing I, B.Pure (fun j => (X.fiber W.zero).F ((p:ℤ)+j)) := by
  let s := markEval W W.zero
  let b : Module.Basis I ℚ ((Cell.single (asSFT Z)).HB (Sp.pt s) ℚ (2*(p:ℤ))) := m.b W.zero
  have hf : FitsMHS (Sp.pt s) b (X.fiber W.zero) := hm.mhs W.zero
  have he := analyticBasis_flag Z s (2*(p:ℤ)) b hZ hf
  simp_rw [he]
  exact pure_coords Z hZ hz s p _ (analyticBasis_star Z s _ b)

include hm hZ in
theorem geometric_hodge (v : qFiber Z (2*(p:ℤ)) W.zero)
    (hv : complexBetti v.val ∈ (Z.MH (markEval W W.zero)).F p) :
    (fun i => (((geometricBasis m W.zero).repr v i : ℚ) : ℂ)) ∈ (X.fiber W.zero).F p := by
  let s := markEval W W.zero
  let b : Module.Basis I ℚ ((Cell.single (asSFT Z)).HB (Sp.pt s) ℚ (2*(p:ℤ))) := m.b W.zero
  have hf : FitsMHS (Sp.pt s) b (X.fiber W.zero) := hm.mhs W.zero
  rw [analyticBasis_flag Z s (2*(p:ℤ)) b hZ hf]
  exact ⟨toComplex v,hv,funext (analyticBasis_repr Z s (2*(p:ℤ)) b v)⟩

end Hall
end AbsoluteHodge.Bridge.Disk
