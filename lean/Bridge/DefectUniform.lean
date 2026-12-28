module
public import Bridge.DefectPure

/-! On a marked base one matrix works at every point. It comes from a fixed
relative projective embedding, transported using the Weyl comparison. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1200000
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing P6.PoGeo CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped Common.Analytic Matrix

variable {W : Hall} {Y : QP W.A} (hY : Y.Proj) {d : ℕ} (hd : Y.Dim d)
    (p : ℤ) {ι : Type} [Fintype ι] (e : fiber Y (2*p) W.zero ≃ₗ[ℂ] (ι → ℂ))

include hd in
theorem pure_mark (he : ∀ x, e (conjugate Y (markEval W W.zero) (2*p) x) = star (e x)) :
    ∃ B : Matrix ι ι ℂ, ∀ t, PurePol B (fun j => markedF hY e (p+j) t) := by
  obtain ⟨I,hI,i,hi⟩ := hY.exists_closed
  let := Fintype.ofFinite I
  have : Mono i.hom := (Sch.mono_scheme_iff _).mp inferInstance
  let s := markEval W
  have : CompactSpace (Y.space.pt (s W.zero)) :=
    Y.space.compactSpace_pt_of_universallyClosed _
  let L := frameWeyl Y hY hd (s W.zero) (i.hom.fs _) p e
  obtain ⟨B,hB,hL⟩ := real_matrix L (frameWeyl_real Y hY hd (s W.zero) (i.hom.fs _) p e he)
  refine ⟨B,fun t => ?_⟩
  have : CompactSpace (Y.space.pt (s t)) :=
    Y.space.compactSpace_pt_of_universallyClosed _
  let f := markedFrame hY e t
  have hf (x) : f (conjugate Y (s t) (2*p) x) = star (f x) := by
    refine (markedBar_frame hY e t x).symm.trans ?_
    change e (conjugate _ _ _ (e.symm (f x))) = _
    rw [he,LinearEquiv.apply_symm_apply]
  apply pure_slice Y hY hd (s t) (i.hom.fs _) p f hf B hB
  have eq (x : ι → ℂ) : e.symm x = carry hY t W.zero (f.symm x) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (f.apply_symm_apply x).symm
  have comp (x y : ι → ℂ) : L x y = frameWeyl Y hY hd (s t) (i.hom.fs _) p f x y := by
    change weylForm Y (s W.zero) p (i.hom.fs _) hY hd (e.symm x).val (e.symm y).val = _
    rw [eq,eq]
    exact pairing_motion i hY.woven.universal ((PathQ.some t W.zero).push s.continuous)
      hY hd p (f.symm x).val (f.symm y).val
  intro x y
  rw [hL,comp,comp]

end AbsoluteHodge.Bridge.Disk
