module
public import OAI.NumberTheory.Transcendence.Lefschetz.SNCChart
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! Analytic generators with locally divisible transition functions from
the actual Cartier ideal. This works without a global hyperplane. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Cartier
open AlgebraicGeometry CategoryTheory Filter Set Topology
open OAI.NumberTheory.Transcendence Analytic
set_option maxHeartbeats 1100000
variable {Y : Type} [TopologicalSpace Y] [Plots Y]

structure Equations (B : Set Y) where
  f : Y → Y → ℂ
  U : Y → Set Y
  near : ∀ x, U x ∈ 𝓝 x
  hol : ∀ x y, y ∈ U x → HolAt (f x) y
  zero : ∀ x y, y ∈ U x → (f x y = 0 ↔ y ∈ B)
  div : ∀ i j x, x ∈ U i → x ∈ U j → ∃ u : Y → ℂ, HolAt u x ∧
    ∀ᶠ y in 𝓝 x, f j y = f i y * u y

variable {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)
    {D : X.X.IdealSheafData}

theorem equations (h : D.IsCartier) :
    Nonempty (Equations {x : X.pt s | x.val.support ∈ D.support}) := by
  choose z r e using fun x : X.pt s => h.exists_span x.val.support
  let U (x : X.pt s) : Set (X.pt s) := {y | X.X.RegAt y.val.support (z x) ∧
    D.stalk y.val.support = Ideal.span {z x y.val.support}}
  have cont (x : X.pt s) := (Scheme.pt.continuous_support.tendsto x.val).comp
    (continuous_subtype_val.tendsto x)
  refine ⟨fun x y => y.val.eval (z x),U,?_,?_,?_,?_⟩
  · intro x
    change ∀ᶠ y in 𝓝 x, y ∈ U x
    filter_upwards [(cont x).eventually ((r x).eventually.and (e x))] with y g using ⟨g.1,g.2.1⟩
  · exact fun _ _ hy => X.π.regAt_eval hy.1
  · intro x y hy
    rw [mem_ofPred_eq,D.mem_support_iff_stalk_ne_top,hy.2,Ne,Ideal.span_singleton_eq_top,
      ← isUnit_map_iff y.val.evalOs,← y.val.eval_def,isUnit_iff_ne_zero,not_ne_iff]
  · intro i j x hi hj
    have m : z j x.val.support ∈ Ideal.span {z i x.val.support} := by
      rw [← hi.2,hj.2]
      exact Ideal.subset_span (mem_singleton _)
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp m
    obtain ⟨t,ht,et⟩ := X.X.exists_regAt a
    have eq : z j x.val.support = (z i * t) x.val.support := by
      rw [Pi.mul_apply,et]; exact ha
    refine ⟨fun y => y.val.eval t,X.π.regAt_eval ht,?_⟩
    filter_upwards [(cont x).eventually (hj.1.eventuallyEq (hi.1.mul ht) eq)] with y hy
    change z j y.val.support = (z i * t) y.val.support at hy
    rw [y.val.eval_def,hy,Pi.mul_apply,map_mul]
    rfl

#print axioms equations
end AbsoluteHodge.Bridge.Disk.Shore.Cartier
