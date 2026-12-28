module
public import Bridge.HodgePropagatePath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobTracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.MotionOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CompactFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ehresmann

/-! The two opposed filtrations on an actual projective Betti slice. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (X : QP R) (r : R →+* ℂ) (n p : ℤ)
local notation "B" => X.B r ℂ

def grade : (B) →ₗ[ℂ] (B).slice n where
  toFun x := ⟨(B).part n x, DG.mem_slice.mpr ((B).deg_part n x)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext ((B).part_smul n a x)

def cutF : Submodule ℂ ((B).slice n) :=
  (((X.MH r).F p).toSubmodule ℂ).comap ((B).sliceSubmodule ℂ n).subtype

def cutG : Submodule ℂ ((B).slice n) :=
  (((X.MH r).G p).toSubmodule ℂ).comap ((B).sliceSubmodule ℂ n).subtype

theorem step_iff (h : X.Proj) (x) :
    x ∈ (X.scene r).step p ↔ x ∈ (X.MH r).F p := by
  obtain ⟨u,rfl⟩ := (X.scene r).per_bijective.surjective x
  exact (Scene.per_mem_step _).trans (((X.dRF_tracks r h p).mem u).symm)

theorem grade_cut (h : X.Proj) (x) (hx : x ∈ (X.scene r).step p) :
    grade X r n x ∈ cutF X r n p :=
  ((X.MH r).F p).part_mem ((step_iff X r p h x).mp hx) n

theorem opposed (h : X.Proj) : IsCompl (cutF X r n p) (cutG X r n (n+1-p)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    have dx := DG.mem_slice.mp x.property
    have hw := X.MH_projBound r h le_rfl dx
    exact Subtype.ext ((X.MH_bounds r).w_bot (show n-1 < n by omega) dx
      ((X.MH_good r).sep n p ⟨⟨Submodule.mem_sup_right hx,Submodule.mem_sup_right hy⟩,hw⟩))
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    have dx := DG.mem_slice.mp x.property
    have hw := X.MH_projBound r h le_rfl dx
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp ((X.MH_good r).opp n p hw)
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    have zero : (B).part n z = 0 := (X.MH_bounds r).w_bot (show n-1 < n by omega)
      ((B).deg_part _ _) (((X.MH r).W (n-1)).part_mem hz n)
    refine Submodule.mem_sup.mpr ⟨grade X r n a,((X.MH r).F p).part_mem ha.2 n,
      grade X r n b,((X.MH r).G _).part_mem hb.2 n,Subtype.ext ?_⟩
    change (B).part n a + (B).part n b = x.val
    have ee := congrArg ((B).part n) e
    rwa [map_add,map_add,zero,add_zero,dx.eq] at ee

def conjugate : (B).slice n →ₗ[ℝ] (B).slice n where
  toFun := (bCoeff _ (starRingEnd ℂ).toAddMonoidHom).slice n
  map_add' := map_add _
  map_smul' a x := Subtype.ext
    ((bCoeff_linear _ (starRingEnd ℂ).toAddMonoidHom ℝ
      (fun r x => by simp [Complex.real_smul])).map_smul a x.val)

theorem conjugate_twice (x) :
    conjugate X r n (conjugate X r n x) = x := by
  apply Subtype.ext
  change bCoeff _ (starRingEnd ℂ).toAddMonoidHom
    (bCoeff _ (starRingEnd ℂ).toAddMonoidHom x.val) = x.val
  have e : (starRingEnd ℂ).toAddMonoidHom.comp (starRingEnd ℂ).toAddMonoidHom = .id ℂ :=
    AddMonoidHom.ext fun z => star_star z
  rw [bCoeff_bCoeff,e,bCoeff_id]
  rfl

theorem conjugate_F {x} (h : x ∈ cutF X r n p) :
    conjugate X r n x ∈ cutG X r n p := (X.MH_real r).f p h

theorem conjugate_G {x} (h : x ∈ cutG X r n p) :
    conjugate X r n x ∈ cutF X r n p := (X.MH_real r).g p h

theorem finite_slice (h : X.Proj) : Module.Finite ℂ ((B).slice n) := by
  have : Module.Finite ℂ (B) := (X.scene r).finiteType.finite_self ℂ
  exact inferInstanceAs (Module.Finite ℂ ((B).sliceSubmodule ℂ n))

end AbsoluteHodge.Bridge.Disk
