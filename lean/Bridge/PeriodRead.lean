module

public import Bridge.ReadTwist

/-! Read a twisted period column in the de Rham frame and after pullback. -/

public section
namespace AbsoluteHodge.Bridge

open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups MumfordTate

local notation "sQ" => (Algebra.ofId ℚ ℂ)
variable {n : Type} [Fintype n] [DecidableEq n]
    (Y : SchFT ℚ) (j : ℕ)
    (r : (Cell.single Y).Frames (sQ).toRingHom (2*(j:ℤ)) n)
    (S : Sys ⊥ n)
    (hP : S.P.val = (2 * Real.pi * Complex.I)^j • r.period.val)
    (v : Betti (Cell.single Y) (2*(j:ℤ)) sQ)

include hP in
theorem read_period :
    r.D (S.P.val *ᵥ vecMap (algebraMap ℚ ℂ) (r.b.equivFun v)) =
      twisted (Cell.single Y) (2*(j:ℤ)) j sQ v := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  rw [hP,smul_mulVec,map_smul,r.D_period,twisted]
  exact congrArg ((2 * Real.pi * Complex.I)^j • ·) (r.B_repr v)

include hP in
theorem read_period_pull {k : Type} [Field k] [Algebra ℚ k] (Z : SchFT k)
    (f : Cell.Along (Cell.single Z) (Cell.single Y) (Sp.map (algebraMap ℚ k)))
    (t : k →ₐ[ℚ] ℂ) (c : n → k)
    (hc : t ∘ c = S.P.val *ᵥ vecMap (algebraMap ℚ ℂ) (r.b.equivFun v)) :
    (Cell.single Z).period t.toRingHom (2*(j:ℤ))
      (∑ i, c i • f.pullD _ (r.d i)) =
      twisted (Cell.single Z) (2*(j:ℤ)) j t
        (f.pullB ℚ _ (Geo.hol_pt_comp (show t.toRingHom.comp (algebraMap ℚ k) =
          (sQ).toRingHom from Subsingleton.elim _ _)) v) := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  have e : t.toRingHom.comp (algebraMap ℚ k) = (sQ).toRingHom := Subsingleton.elim _ _
  have h := congrArg (f.pullB ℂ (2*(j:ℤ)) (Geo.hol_pt_comp e)) (read_period Y j r S hP v)
  rw [← hc,r.D_apply,map_sum,twisted,map_smul] at h
  rw [map_sum,twisted]
  simp only [map_smulₛₗ, Cell.Along.period_pullD _ e]
  simp only [map_smul, Cell.Frames.dc, Function.comp_apply] at h
  refine h.trans ?_
  exact congrArg ((2 * Real.pi * Complex.I)^j • ·)
    (f.postS_pullB _ (Geo.hol_pt_comp e) (algebraMap ℚ ℂ).toAddMonoidHom v).symm

end AbsoluteHodge.Bridge

