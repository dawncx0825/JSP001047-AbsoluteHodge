module
public import Bridge.TateDot
public import Bridge.CuspDense
public import Bridge.PolarVariation
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
public import Bridge.OrbitRealFiber
public import Bridge.BasisTwist
public import Bridge.OrbitRealPure
public import Bridge.RationalMeasurement
import OAI.NumberTheory.Transcendence.Geo.Along.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LefschetzHodge

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest.Tate
open AlgebraicGeometry CategoryTheory TopologicalSpace Matrix Module
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Groups
open scoped Common.Analytic
open Disk
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000


variable {H : Hall} {Y : SchFT H.A} {p q : ℕ}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem atUnit_mul (B : Matrix I J ℚ) (x : J × Unit → ℂ) :
    atUnit ((inflate B).map (algebraMap ℚ ℂ) *ᵥ x) =
      B.map (algebraMap ℚ ℂ) *ᵥ atUnit x := by
  funext i
  simp [atUnit,inflate,mulVec,dotProduct,Fintype.sum_prod_type]

theorem wt_zero (hs : Smooth Y.π) (hp : IsProjective Y.π)
    {m : Marking H I (Cell.single Y) (2*(p:ℤ))}
    {A : HodgeSystem 2 H I} (h : m.DefinesRail A) (s : H.Mark) :
    SingleWeight ((A.tensor (line H p)).fiber s) 0 := by
  obtain ⟨B,g⟩ := projective_glow.polar_single hs hp m h
  have u : SingleWeight (A.fiber s) (2*(p:ℤ)) := g.weight s
  have v := u.twist (-(p:ℤ))
  rw [show 2*(p:ℤ)+(-p + -p) = 0 by omega] at v
  exact v

theorem hodge : HodgePairings := by
  intro W inj S hs hp p q dim l e _ m n A M h u s
  let := GriffithsVariation.holds
  let Z := SnPair.compact S
  have hc : Compatible (Cell.single S) := Compatible.single Z
  have a := (GriffithsVariation.horizontal hc h).tensor
    (HodgeSystem.Horizontal.powers 2 W Unit p)
  have b := (GriffithsVariation.horizontal hc u).tensor
    (HodgeSystem.Horizontal.powers 2 W Unit q)
  refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩,?_,?_⟩
  · intro w
    have wt := (wt_zero hs hp h s).dual
    rw [neg_zero] at wt
    change _ ≤ ((A.tensor (line W p)).fiber s).dual.W w
    rw [wt_zero hs hp u s w,wt w]
    split
    · exact le_top
    · rw [Submodule.map_bot]
  · intro j
    refine Shore.dense_flag b a.dual _ j ?_ s
    intro t ht
    rintro _ ⟨y,hy,rfl⟩
    have hy' := (tensor_tate_iff (M.fiber t) q j y).mp hy
    apply (dual_tate_iff (A.fiber t) p j _).mpr
    rw [Matrix.mulVecLin_apply,atUnit_mul,← gram_at_injective t hs hp m n dim h u inj ht]
    apply mem_dotPerp.mpr
    intro x hx
    exact gram_dot hs hp m n t dim h u (by omega) x hx (atUnit y) hy'

theorem projective_duality : ProjectivePairings := arithmetic_done hodge

theorem product_spreading (g : DegreeTwo) : ProductSpreading :=
  products g projective_duality

theorem absolute_of_degree_two (g : DegreeTwo) (c : AffineCusp) : JSP001047 :=
  absolute_of_products (product_spreading g) c

#print axioms hodge
#print axioms projective_duality
#print axioms product_spreading
#print axioms absolute_of_degree_two
#check absolute_of_degree_two
end AbsoluteHodge.Bridge.RankTest.Tate
