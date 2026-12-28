module
public import Bridge.DefectChart

/-! Every component in a trail satisfies the short-path criterion in
arbitrary dimension. Hence geometric invariance at one marking of each
component suffices for flatness of every projected defect along the trail. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate Sing Topology Filter
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open scoped BSD.Common.Analytic TensorProduct
open Polynomial

variable {W Z : Hall} {Y : QP W.A} (hY : Y.Proj)
    {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A} {idx : σ → ι} {n : ℤ}

theorem shortTests_chart (F : Pass Z W) (Q : MvPolynomial σ Z.E)
    [Algebra (Localization.Away Q) Z.A] [IsScalarTower Z.E (Localization.Away Q) Z.A]
    [Module.Finite (Localization.Away Q) Z.A] [Algebra.Etale (Localization.Away Q) Z.A] :
    shortTests hY (n := n) (passEval F).continuous Z.loc.continuous := by
  intro x
  let f := localCoordinates (Z := Z) Q
  filter_upwards [nearby_segments (localCoordinates_etale Q) x] with y hy
  obtain ⟨a,ha,hx,hy,he⟩ := hy
  rw [← hx,← hy]
  let γ := PathQ.some (0 : unitInterval) 1
  let c := (Polynomial.C : ℂ →+* ℂ[X]).comp (algebraMap Z.E ℂ)
  let b : σ → ℂ[X] := fun i => (1-X)*C (f x i) + X*C (f y i)
  let j := MvPolynomial.eval₂Hom c b
  let k : ℂ[X] →+* C(unitInterval,ℂ) :=
    Sch.curveHom (fun t : unitInterval => evalRingHom (t.val:ℂ)) (fun p => by
      change Continuous fun t : unitInterval => eval (t.val:ℂ) p
      fun_prop)
  refine ⟨γ.push ha,testPath.away hY F Q a ha j ?_ k ?_ ?_ γ n⟩
  · intro z
    exact MvPolynomial.eval₂Hom_C _ _ _
  · intro t z
    exact eval_C
  · intro t i
    have e : j (MvPolynomial.X i) = b i := MvPolynomial.eval₂Hom_X' _ _ _
    rw [e,he]
    change eval (t.val:ℂ) (b i) = ((1-t.val) • f x + t.val • f y) i
    simp [b, Complex.real_smul]
    exact mul_comm _ _

theorem shortTests_couple (c : Couple W g idx) :
    shortTests hY (n := n) (passEval c.pass).continuous c.Z.loc.continuous := by
  obtain ⟨_,_,_,hfin,het,_⟩ := c.base.2.facts.faceted
  exact shortTests_chart hY c.pass (c.e.D.map (algebraMap ℤ c.Z.E))

theorem measured_couple (c : Couple W g idx) (v : fiber Y n W.zero)
    (hv : fixedOnPass hY v c.pass) (p : ℤ) (x y : c.Z.Mark) :
    measured hY v p (c.pass.lift x) = measured hY v p (c.pass.lift y) :=
  measured_pass hY v c.pass (shortTests_couple hY c) hv p x y

theorem flatAlong_of_fixed (c : ℕ → Couple W g idx) (v : fiber Y n W.zero)
    (hv : ∀ᶠ i in atTop, fixedOnPass hY v (c i).pass)
    (p : ℤ) (d : fiber Y n W.zero → ℝ) :
    FlatAlong c (d ∘ measured hY v p) :=
  measured_flat hY c v (fun i => shortTests_couple hY (c i)) hv p d

end AbsoluteHodge.Bridge.Disk
