module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitMinor
open Matrix Module Topology
local notation "Z" => ℤ_[2]
local notation "F" => ℚ_[2]

variable {I : Type*} {n : Type} {q : ℕ}

/-- The two-adic linear span, before choosing any rows. -/
def fieldSpan (x : I → n → Z) : Submodule F (n → F) :=
  Submodule.span F (Set.range fun i j => (x i j : F))

def rows (x : I → n → Z) (g : Fin q → I) : Matrix (Fin q) n Z :=
  of fun i => x (g i)

/-- Transpose the minor to use the column form of Cramer's rule. -/
def minor (x : I → n → Z) (g : Fin q → I) (a : Fin q → n) : Matrix (Fin q) (Fin q) F :=
  of fun i j => (x (g j) (a i) : F)

structure Pivot (x : I → n → Z) (q : ℕ) where
  pick : Fin q → I
  cols : Fin q → n
  unit : IsUnit (minor x pick cols).det
  maximal (g : Fin q → I) : ‖(minor x g cols).det‖ ≤ ‖(minor x pick cols).det‖
  rank : finrank F (fieldSpan x) = q

private lemma maximum {α : Type*} (f : α → Z) (a : α) (ha : f a ≠ 0) :
    ∃ b, f b ≠ 0 ∧ ∀ j, ‖f j‖ ≤ ‖f b‖ := by
  classical
  let P (m : ℕ) := ∃ i, f i ≠ 0 ∧ (f i).valuation = m
  have h : ∃ m, P m := ⟨_,a,ha,rfl⟩
  obtain ⟨b,hb,he⟩ := Nat.find_spec h
  refine ⟨b,hb,fun j => ?_⟩
  by_cases hj : f j = 0
  · rw [hj,norm_zero]; exact norm_nonneg _
  have hle := Nat.find_min' h (m := (f j).valuation) ⟨j,hj,rfl⟩
  rw [PadicInt.norm_eq_zpow_neg_valuation hj,PadicInt.norm_eq_zpow_neg_valuation hb,he]
  exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (Int.ofNat_le.mpr hle))

variable [Fintype n]

private lemma extract {v : I → n → F}
    (h : finrank F (Submodule.span F (Set.range v)) = q) :
    ∃ g : Fin q → I, Submodule.span F (Set.range (v ∘ g)) =
      Submodule.span F (Set.range v) := by
  obtain ⟨ι,f,_,he,hl⟩ := exists_linearIndependent' F v
  let := hl.finite
  let := Fintype.ofFinite ι
  have hc : Fintype.card ι = q :=
    (linearIndependent_iff_card_eq_finrank_span.mp hl).trans
      ((congrArg (fun S : Submodule F (n → F) => finrank F S) he).trans h)
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨f ∘ e,(congrArg (Submodule.span F) (e.surjective.range_comp (v ∘ f))).trans he⟩

private lemma full_minor {x : I → n → Z} (h : finrank F (fieldSpan x) = q) :
    ∃ g : Fin q → I, ∃ a, IsUnit (minor x g a).det := by
  obtain ⟨g,hg⟩ := extract (v := fun i j => (x i j : F)) h
  let A : Matrix (Fin q) n F := of fun i j => (x (g i) j : F)
  have hd : finrank F (Submodule.span F (Set.range A.col)) = q := by
    rw [← Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_row]
    exact (congrArg (fun S : Submodule F (n → F) => finrank F S) hg).trans h
  obtain ⟨a,ha⟩ := extract hd
  have he : Submodule.span F (Set.range A.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hd,finrank_pi,Fintype.card_fin])
  refine ⟨g,a,?_⟩
  rw [← Matrix.det_transpose]
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  change Function.Surjective (minor x g a)ᵀ.mulVecLin
  apply LinearMap.range_eq_top.mp
  rw [Matrix.range_mulVecLin]
  exact ha.trans he

/-- The family can be infinite. A maximum exists by discreteness of the valuation. -/
theorem pick {x : I → n → Z} (h : finrank F (fieldSpan x) = q) :
    Nonempty (Pivot x q) := by
  obtain ⟨g,a,hg⟩ := full_minor h
  let M (s : Fin q → I) : Matrix (Fin q) (Fin q) Z := of fun i j => x (s j) (a i)
  have e (s : Fin q → I) : ((M s).det : F) = (minor x s a).det :=
    (algebraMap Z F).map_det (M s)
  have hn : (M g).det ≠ 0 := fun hs => hg.ne_zero ((e g).symm.trans
    (PadicInt.coe_eq_zero.mpr hs))
  obtain ⟨b,hb,hm⟩ := maximum (fun s => (M s).det) g hn
  refine ⟨b,a,isUnit_iff_ne_zero.mpr ?_,fun s => ?_,h⟩
  · rw [← e]; exact mt PadicInt.coe_eq_zero.mp hb
  · rw [← e,← e]; exact hm s

namespace Pivot
variable {x : I → n → Z} (p : Pivot x q)

def T : Matrix (Fin q) n Z := rows x p.pick
def A : Matrix n (Fin q) F := of fun j i => (x (p.pick i) j : F)
def D := minor x p.pick p.cols

omit [Fintype n] in
theorem injective_field : Function.Injective p.A.mulVec := by
  intro a b h
  exact (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det p.D).mpr p.unit))
      (show p.D *ᵥ a = p.D *ᵥ b from funext fun i => congrFun h (p.cols i))

omit [Fintype n] in
lemma embed (v : Fin q → Z) (j : n) :
    ((v ᵥ* p.T) j : F) = (p.A *ᵥ fun i => (v i : F)) j := by
  change _ = ((p.T.map (algebraMap Z F))ᵀ *ᵥ fun i => (v i : F)) j
  rw [Matrix.mulVec_transpose]
  exact (algebraMap Z F).map_vecMul p.T v j

omit [Fintype n] in
theorem injective : Function.Injective (fun a => a ᵥ* p.T) := by
  intro a b h
  have hm : p.A *ᵥ (fun i => (a i : F)) = p.A *ᵥ (fun i => (b i : F)) := by
    ext j
    rw [← p.embed,← p.embed,show a ᵥ* p.T = b ᵥ* p.T from h]
  exact funext fun i => PadicInt.ext (congrFun (p.injective_field hm) i)

theorem range_eq : LinearMap.range p.A.mulVecLin = fieldSpan x := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨p.pick i,rfl⟩
  · rw [LinearMap.finrank_range_of_inj (show Function.Injective p.A.mulVecLin from p.injective_field),
      finrank_pi,Fintype.card_fin,p.rank]

omit [Fintype n] in
theorem bound (s : I) (i : Fin q) :
    ‖(p.D⁻¹ *ᵥ (fun j => (x s (p.cols j) : F))) i‖ ≤ 1 := by
  let v := fun j => (x s (p.cols j) : F)
  have h : p.D.updateCol i v = minor x (Function.update p.pick i s) p.cols := by
    ext u w
    by_cases hw : w = i
    · subst w; simp [minor,v]
    · simp [hw,D,minor]
  have he : p.D⁻¹ = p.D.det⁻¹ • p.D.adjugate := by
    rw [Matrix.nonsing_inv_apply p.D p.unit]
    simp [D]
  rw [he,smul_mulVec,← cramer_eq_adjugate_mulVec,Pi.smul_apply,smul_eq_mul,cramer_apply,
    h,norm_mul,norm_inv]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr p.unit.ne_zero)).mpr (by rw [mul_one]; exact p.maximal _)

def coeff (s : I) (i : Fin q) : Z :=
  ⟨(p.D⁻¹ *ᵥ (fun j => (x s (p.cols j) : F))) i,p.bound s i⟩

theorem expand (s : I) : p.coeff s ᵥ* p.T = x s := by
  have hs : (fun j => (x s j : F)) ∈ LinearMap.range p.A.mulVecLin := by
    rw [p.range_eq]
    exact Submodule.subset_span ⟨s,rfl⟩
  obtain ⟨u,hu⟩ := hs
  have hd : (fun j => (x s (p.cols j) : F)) = p.D *ᵥ u :=
    funext fun j => (congrFun hu (p.cols j)).symm
  have hc : (fun i => (p.coeff s i : F)) = u := by
    change p.D⁻¹ *ᵥ (fun j => (x s (p.cols j) : F)) = u
    rw [hd,mulVec_mulVec,Matrix.nonsing_inv_mul p.D p.unit,one_mulVec]
  funext j
  apply PadicInt.ext
  rw [p.embed,hc]
  exact congrFun hu j

theorem spans : Submodule.span Z (Set.range p.T.row) = Submodule.span Z (Set.range x) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨p.pick i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun Z).mpr
      ⟨p.coeff s,(Matrix.vecMul_eq_sum _ p.T).symm.trans (p.expand s)⟩

end Pivot
end AbsoluteHodge.Bridge.OrbitMinor
