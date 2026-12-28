module
public import Bridge.ObsPins
public import Bridge.RationalIsolation

/-! The rational basis and the scaled integral lattice in its complex frame. -/
@[expose] public noncomputable section
set_option maxHeartbeats 650000
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing P6.PoGeo
open Module AbsoluteHodge.Bridge.Disk
open scoped Common.Analytic

variable {R : Type} [CommRing R] (Y : QP R) (s : R →+* ℂ) (n : ℤ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ ((Y.B s ℚ).slice n))

def extendBasis : Basis ι ℂ ((Y.B s ℂ).slice n) :=
  (b.baseChange ℂ).map (LinearEquiv.ofBijective _ (Y.inflateN_bijective ℂ s n))

def coords := (extendBasis Y s n b).equivFun

theorem extend_apply (i) :
    extendBasis Y s n b i = scalarBetti (T := Y) (b i) := by
  rw [extendBasis,Basis.map_apply,Basis.baseChange_apply]
  exact inflateN_emb _ _ _ _

theorem coords_basis (i) :
    coords Y s n b (scalarBetti (T := Y) (b i)) = Pi.single i 1 := by
  rw [← extend_apply]
  funext j
  rw [coords,Basis.equivFun_self]
  simp [Pi.single_apply,eq_comm]

theorem coords_rat (v : (Y.B s ℚ).slice n) (j) :
    coords Y s n b (scalarBetti (T := Y) v) j = (b.equivFun v j : ℂ) := by
  let g := (bCoeff (Y.pt s) (algebraMap ℚ ℂ).toAddMonoidHom).slice n
  have hg (q : ℚ) (w) : g (q • w) = (q:ℂ) • g w :=
    Subtype.ext (bCoeff_semilinear (Y.pt s) (algebraMap ℚ ℂ).toAddMonoidHom (algebraMap ℚ ℂ)
      (fun _ _ => map_mul (algebraMap ℚ ℂ) _ _) q w.val)
  change coords Y s n b (g v) j = _
  conv_lhs => rw [← b.sum_repr v]
  have he (i) : coords Y s n b (g (b i)) = Pi.single i 1 := coords_basis Y s n b i
  rw [map_sum,map_sum]
  simp only [hg,map_smul,he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp [Pi.single_apply,Basis.equivFun_apply]

theorem coords_int (v : ι → ℂ) (hv : ∀ i, ∃ m : ℤ, (m:ℂ) = v i) :
    ∃ w : (Y.B s ℚ).slice n, coords Y s n b (scalarBetti (T := Y) w) = v := by
  choose m hm using hv
  refine ⟨b.equivFun.symm (fun i => (m i:ℚ)),funext fun j => ?_⟩
  rw [coords_rat,LinearEquiv.apply_symm_apply]
  exact (Rat.cast_intCast _).trans (hm j)

theorem coords_conj (v) :
    coords Y s n b (conjugate Y s n v) = star (coords Y s n b v) := by
  let B := extendBasis Y s n b
  have hb (i) : conjugate Y s n (B i) = B i := by
    unfold B
    rw [extend_apply]
    apply Subtype.ext
    change bCoeff _ (starRingEnd ℂ).toAddMonoidHom
      (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom (b i).val) = _
    rw [bCoeff_bCoeff]
    have eq : (starRingEnd ℂ).toAddMonoidHom.comp (algebraMap ℚ ℂ).toAddMonoidHom =
        (algebraMap ℚ ℂ).toAddMonoidHom := by
      exact congrArg RingHom.toAddMonoidHom
        (Subsingleton.elim ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) _)
    rw [eq]
    rfl
  change B.equivFun (conjugate Y s n v) = star (B.equivFun v)
  apply B.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply]
  conv_lhs => rw [← B.sum_repr v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjugate_smul,hb]
  rfl

end AbsoluteHodge.Bridge.ObsGeom
