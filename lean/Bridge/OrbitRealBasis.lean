module
public import Bridge.OrbitRealFiber
public import Bridge.DefectRealFrame

/-! The rational basis supplied by the geometric marking complexifies to
a real frame. The original Hodge condition reads off a coordinate vector
in this same frame. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open scoped Common.Analytic
attribute [local instance] Cell.HBFinite.assembled

variable {R : Type} [CommRing R] (Y : QP R) (s : R →+* ℂ) (n : ℤ)
    {I : Type} (b : Module.Basis I ℚ ((Cell.single (asSFT Y)).HB (Sp.pt s) ℚ n))

def analyticBasis : Module.Basis I ℂ ((Y.B s ℂ).slice n) :=
  ((Cell.single (asSFT Y)).castBasis (Sp.pt s) n ℚ ℂ b).map (fiberK Y s ℂ n)

theorem analyticBasis_apply (i : I) :
    analyticBasis Y s n b i =
      (Sing.bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice n (fiberRead Y s n (b i)) := by
  rw [analyticBasis,Module.Basis.map_apply,Cell.castBasis_apply,fiberK_cast]

theorem analyticBasis_real (i : I) :
    conjugate Y s n (analyticBasis Y s n b i) = analyticBasis Y s n b i := by
  rw [analyticBasis_apply]
  apply Subtype.ext
  let a := (algebraMap ℚ ℂ).toAddMonoidHom
  have he : (starRingEnd ℂ).toAddMonoidHom.comp a = a :=
    congrArg RingHom.toAddMonoidHom (Subsingleton.elim ((starRingEnd ℂ).comp
      (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ))
  exact (Sing.bCoeff_bCoeff (starRingEnd ℂ).toAddMonoidHom a _).trans
    (congrArg (fun u => Sing.bCoeff _ u (fiberRead Y s n (b i)).val) he)

variable [Fintype I]

theorem analyticBasis_star (v : (Y.B s ℂ).slice n) :
    (analyticBasis Y s n b).equivFun (conjugate Y s n v) =
      star ((analyticBasis Y s n b).equivFun v) := by
  let B := analyticBasis Y s n b
  apply B.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Module.Basis.equivFun_symm_apply]
  conv_lhs => rw [← B.sum_repr v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjugate_smul,analyticBasis_real]
  rfl

theorem analyticBasis_symm (u : I → ℂ) :
    (analyticBasis Y s n b).equivFun.symm u = fiberK Y s ℂ n (betti b u) := by
  rw [Module.Basis.equivFun_symm_apply,betti,Fintype.linearCombination_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [analyticBasis,Module.Basis.map_apply,Cell.castBasis_apply,map_smul]

theorem analyticBasis_repr (v : (Y.B s ℚ).slice n) (i : I) :
    (analyticBasis Y s n b).equivFun
        ((Sing.bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom).slice n v) i =
      (((b.map (fiberRead Y s n)).repr v i : ℚ) : ℂ) := by
  obtain ⟨w,rfl⟩ := (fiberRead Y s n).surjective v
  rw [← fiberK_cast,Module.Basis.equivFun_apply,analyticBasis,Module.Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,Cell.castBasis_repr,Module.Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rfl

variable (hY : Y.Proj) [DecidableEq I] {M : Groups.MHS I}

include hY in
theorem analyticBasis_flag (hm : FitsMHS (Sp.pt s) b M) (j : ℤ) :
    M.F j = (cutF Y s n j).map (analyticBasis Y s n b).equivFun.toLinearMap := by
  ext1 u
  rw [Submodule.mem_map_equiv,analyticBasis_symm]
  exact geometric_hodge_iff Y hY s n b hm j u

end AbsoluteHodge.Bridge.Disk
