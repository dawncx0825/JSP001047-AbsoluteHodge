module
public import Bridge.GenericPass
public import Bridge.ScreenVariableTrail
public import Bridge.OrbitRealFramed
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsResults

/-! Incorporate the comparison and its inverse into the marked base
at a generic complex point. Arbitrary algebraic relations are preserved. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open AlgebraicGeometry Matrix
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OrbitFrame Isolate
open scoped BSD.Common.Analytic

theorem generic_matrix (V : Hall) {I : Type} [Fintype I] [DecidableEq I] (A : GL I ℂ) :
    ∃ (H : Hall) (F : Pass H V) (C : GL I H.A),
      F.Pointed ∧ Function.Injective H.a ∧ GeneralLinearGroup.map (H.eval H.zero) C = A := by
  let x (t : Bool × I × I) : ℂ :=
    if t.1 then A.val t.2.1 t.2.2 else A.inv t.2.1 t.2.2
  obtain ⟨H,F,hF,hg,hx⟩ := generic_pass V x
  choose c hc using hx
  let M : Matrix I I H.A := .of fun i j => c (true,i,j)
  let N : Matrix I I H.A := .of fun i j => c (false,i,j)
  let τ := H.a.toRingHom
  have hm : M.map τ = A.val := Matrix.ext fun i j => hc (true,i,j)
  have hn : N.map τ = A.inv := Matrix.ext fun i j => hc (false,i,j)
  have left : M * N = 1 := by
    refine Matrix.map_injective (show Function.Injective τ from hg) ?_
    simp only [Matrix.map_mul,hm,hn,A.val_inv]
    ext i j
    by_cases h : i = j <;> simp [h,Matrix.one_apply]
  have right : N * M = 1 := by
    refine Matrix.map_injective (show Function.Injective τ from hg) ?_
    simp only [Matrix.map_mul,hm,hn,A.inv_val]
    ext i j
    by_cases h : i = j <;> simp [h,Matrix.one_apply]
  refine ⟨H,F,⟨M,N,left,right⟩,hF,hg,?_⟩
  rw [Hall.eval,H.loc_zero]
  exact Units.ext hm

end AbsoluteHodge.Bridge.Disk

