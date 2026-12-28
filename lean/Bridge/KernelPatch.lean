module
public import Bridge.KernelCentral
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
/-! Remove all bad parameters except the origin and the moving base
locus. The remaining open is affine and smooth of dimension d+1. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.Kernel
open AlgebraicGeometry CategoryTheory Limits Filter Set
open OAI.NumberTheory.Transcendence IteratedPeriods
open Scheme.Hom LineBundle Scheme.IdealSheafData Scheme.pt IsLocalRing
open Polynomial
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] {Y : SchFT K}
    {b g h : Y.X.Raw} {u : (family Y).X.Raw}
    {I : (family Y).X.IdealSheafData} {ι : Type}
    {D : ι → Y.X.IdealSheafData}

theorem trim {p : K[X]} (hp : p.eval 1 ≠ 0) :
    ∃ d : K[X], d.eval 0 ≠ 0 ∧ ∀ z : (family Y).X,
      IsUnit (time Y z) → IsUnit ((family Y).π.spCoord d z) →
      IsUnit (Sp.raw p ((family Y).π z)) := by
  have ne : p ≠ 0 := fun e => hp (by rw [e,eval_zero])
  obtain ⟨d,eq,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 0
  rw [map_zero,sub_zero] at eq
  refine ⟨d,fun h => nd (dvd_iff_isRoot.mpr h),fun z hx hd => ?_⟩
  apply (isUnit_rawMap (family Y).π _ z).mp
  change IsUnit ((family Y).π.spCoord p z)
  rw [eq,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply]
  exact (hx.pow _).mul hd

abbrev patch (Y : SchFT K) (a : (family Y).X.Raw) (p : K[X]) :=
  (family Y).X.unitOpen ((family Y).π.spCoord p * a)

theorem reg_patch {L : Y.X.Line} {a : (family Y).X.Raw}
    (ha : ((projY Y).lineMap L).Reg a) (p : K[X]) :
    ((projY Y).lineMap L).Reg ((family Y).π.spCoord p * a) :=
  fun x => (ha x).left_mul' (regAt_spCoord ..)

theorem affine_patch [IsProper Y.π] {L : Y.X.Line} (hl : L.IsVeryAmple Y.π)
    {a : (family Y).X.Raw} (ha : ((projY Y).lineMap L).Reg a) (p : K[X]) :
    IsAffineOpen (patch Y a p) := by
  have : IsProper (family Y).π := MorphismProperty.of_isPullback
    (Y.cart (Sp.map Polynomial.C)).pb inferInstance
  have : CompactSpace (family Y).X := QuasiCompact.compactSpace_of_compactSpace (family Y).π
  have := quasiSeparatedSpace_of_quasiSeparated (family Y).π
  exact (hl.baseChange (Y.cart (Sp.map Polynomial.C)).pb).isAmple.isAffineOpen
    (family Y).π (reg_patch ha p)

theorem smooth_patch [Smooth Y.π] [IsLocallyNoetherian (family Y).X]
    {n d : ℕ} (hn : 2 ≤ n) (hb : ∃ a : Y.X.Raw, b = a ^ n)
    (dim : ∀ z, Y.π.rdim z = d+1)
    (e : ∀ x, I.stalk x = Ideal.span {equation Y b g h u x})
    {L : Y.X.Line} (ha : ((projY Y).lineMap L).Reg (slope Y b g h u))
    {p : K[X]} (hp : p.eval 1 ≠ 0)
    (ok : ∀ z, IsUnit (Sp.raw p ((family Y).π z)) → (family Y).π.SNCAt z (combined I D)) :
    ∃ q : K[X], q.eval 0 ≠ 0 ∧ ∀ z : (total I).X,
      incl I z ∈ patch Y (slope Y b g h u) q →
      ((total I).π ≫ line K).SmoothAt z ∧ ((total I).π ≫ line K).rdim z = d+1 := by
  obtain ⟨q,hq,unit⟩ := trim (Y := Y) hp
  refine ⟨q,hq,fun z hz => ?_⟩
  rw [patch,(reg_patch ha q).mem_unitOpen,Pi.mul_apply] at hz
  by_cases ht : IsUnit (time Y (incl I z))
  · have h0 := cut_stratum I D dim z (ok _ (unit _ ht (isUnit_of_mul_isUnit_left hz)))
    have h1 : (line K).SmoothAt ((total I).π z) := (Sp.chart_polynomial _).smoothAt
    refine ⟨h0.1.smoothAt.comp h1,?_⟩
    rw [h0.1.smoothAt.rdim_comp h1,h0.2]
    exact congrArg _ ((Sp.chart_polynomial _).rdim.trans (by simp))
  · exact central_smooth hn hb dim e z ht (isUnit_of_mul_isUnit_right hz)

#print axioms smooth_patch
#print axioms affine_patch
end AbsoluteHodge.Bridge.Affine.Pencil.Kernel
