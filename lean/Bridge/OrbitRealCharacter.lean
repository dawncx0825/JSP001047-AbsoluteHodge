module
public import Bridge.OrbitRealWitness

/-! A one-dimensional target can carry an arbitrary character. It does
not change the vertical invariant subspaces of the dual system. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

variable {W : Hall} {C : Cage W} {p : ℕ} [Fact p.Prime]
    {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] [Unique J]
    {V : HodgeSystem p C.W I} {U : HodgeSystem p C.W J}

def repeatOne (J : Type) (I : Type) : (I → ℚ) →ₗ[ℚ] (I × J → ℚ) where
  toFun x i := x i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] in
theorem repeat_onto : Function.Surjective (repeatOne J I) := by
  intro x
  refine ⟨fun i => x (i,default),?_⟩
  funext i
  change x (i.1,default) = x i
  exact congrArg x (Prod.ext rfl (Subsingleton.elim ..))

theorem entry_ne (u : GL J ℚ) : u.val default default ≠ 0 := by
  have h := congrArg (fun a : Matrix J J ℚ => a default default) u.val_inv
  simp only [Matrix.mul_apply,Fintype.sum_unique,one_apply_eq] at h
  exact left_ne_zero_of_mul_eq_one h

theorem repeat_mul (a : GL I ℚ) (u : GL J ℚ) (x : I → ℚ) :
    (glTens (a,u)).val *ᵥ repeatOne J I x =
      u.val default default • repeatOne J I (a.val *ᵥ x) := by
  funext i
  rcases i with ⟨i,j⟩
  rw [show j = default from Subsingleton.elim ..]
  simp [mulVec,dotProduct,glTens_val,repeatOne,Fintype.sum_prod_type,
    Finset.mul_sum,mul_left_comm,mul_assoc]

theorem irred_character (h : V.IntegralVariation 0) (hi : IrredAtHome C V.toArithmeticSystem) :
    IrredAtHome C (V.dual.tensor U).toArithmeticSystem := by
  obtain ⟨B,hB⟩ := h.polar
  obtain ⟨A,hA,u⟩ := rational_polarization hB
  let f := (repeatOne J I).comp A.mulVecLin
  have onto : Function.Surjective f :=
    repeat_onto.comp (mulVec_surjective_iff_isUnit.mpr u)
  intro L stable hn
  suffices ht : L.comap f = ⊤ by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y,rfl⟩ := onto x
    exact (show y ∈ L.comap f from ht.symm ▸ Submodule.mem_top)
  apply hi
  · intro g hg v hv
    obtain ⟨y,e,r,rfl,hp⟩ := Cage.orbit_iff_mark.mp hg
    have hw := stable _ (Cage.orbit_iff_mark.mpr ⟨y,e,r,rfl,hp⟩) _ hv
    change (glTens ((V.dual.shift y _ e),(U.shift y _ e))).val *ᵥ
      repeatOne J I (A *ᵥ v) ∈ L at hw
    rw [repeat_mul,mulVec_mulVec,rational_shift hB hA,← mulVec_mulVec] at hw
    exact (Submodule.smul_mem_iff L (entry_ne _)).mp hw
  · intro hz
    apply hn
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨v,rfl⟩ := onto x
    have he : v ∈ L.comap f := hx
    rw [hz,Submodule.mem_bot] at he
    rw [he,map_zero]; exact zero_mem _

theorem generates_map (h : V.IntegralVariation 0) (hi : IrredAtHome C V.toArithmeticSystem)
    (f : (V.pull C.gate).Map (U.pull C.gate)) (hf : f.β ≠ 0) :
    C.Generates (V.dual.tensor U) := by
  obtain ⟨v,hv,hn⟩ := guards_nonzero f hf
  exact generates_of_irred (irred_character h hi) hv hn

end AbsoluteHodge.Bridge.Disk
