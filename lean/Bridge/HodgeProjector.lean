module
public import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
public import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
public import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! Rational Hodge lifting by projecting off the entire kernel.
No arithmetic group action is required on the field of definition. -/
@[expose] public section
namespace AbsoluteHodge.Bridge
open Matrix OAI.NumberTheory.Transcendence.Groups
variable {I : Type*} {K : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : RSys K I n} {Y : RSys K I m} {t : RSys K I Unit} {i : I} {h : HT → I}
  {f : Matrix m n ℂ}

theorem lift_hodge_matrix (hp : X.Polarizable i t) (hx : X.Exhausts h)
    (hf : X.IsHom Y f) (p : ℤ) (u : n → ℚ)
    (hu : f *ᵥ (algebraMap ℚ ℂ ∘ u) ∈ Y.F h p) :
    ∃ w : n → ℚ, (algebraMap ℚ ℂ ∘ w) ∈ X.F h p ∧
      f *ᵥ (algebraMap ℚ ℂ ∘ w) = f *ᵥ (algebraMap ℚ ℂ ∘ u) := by
  obtain ⟨P,hP,hid,hr⟩ := hp.projector hf.ker
  have hq := X.isHom_id.sub hP
  obtain ⟨A,hA⟩ := isRationalPoint_matrix_iff_range.mp hq.rat
  let x := algebraMap ℚ ℂ ∘ u
  have him : f.mulVecLin x ∈ (X.F h p).map f.mulVecLin := by
    rw [hf.strict_F hx]
    exact ⟨hu,x,rfl⟩
  obtain ⟨y,hy,he⟩ := him
  have hk : x - y ∈ P.mulVecLin.range := by
    rw [hr,LinearMap.mem_ker,map_sub,he,sub_self]
  obtain ⟨z,hz⟩ := hk
  have eq : (1 - P) *ᵥ x = (1 - P) *ᵥ y := by
    rw [← sub_eq_zero,← Matrix.mulVec_sub,← hz,Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec,Matrix.sub_mul,Matrix.one_mul,hid,sub_self,Matrix.zero_mulVec]
  refine ⟨A *ᵥ u,?_⟩
  have hw : algebraMap ℚ ℂ ∘ (A *ᵥ u) = (1-P) *ᵥ x := by
    rw [← hA]
    exact funext fun j => (algebraMap ℚ ℂ).map_mulVec A u j
  rw [hw]
  constructor
  · rw [eq]
    have hmem : (1 - P).mulVecLin y ∈ (X.F h p).map (1 - P).mulVecLin := ⟨y,hy,rfl⟩
    rw [hq.strict_F hx] at hmem
    exact hmem.1
  · have hkx : P.mulVecLin x ∈ f.mulVecLin.ker := hr ▸ LinearMap.mem_range_self _ x
    change f *ᵥ (P *ᵥ x) = 0 at hkx
    change f *ᵥ ((1-P) *ᵥ x) = _
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,hkx,sub_zero]

end AbsoluteHodge.Bridge
