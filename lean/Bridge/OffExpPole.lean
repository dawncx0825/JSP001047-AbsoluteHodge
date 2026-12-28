module
public import Bridge.OffExpNet
public import Bridge.OffProper

/-! Exponential off-pole bound. Taking exponents to zero and times to
infinity independently gives one positive exponent uniform over all
sufficiently late fibers, all good lifts and all their points. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
open AlgebraicGeometry CategoryTheory Filter Topology Set
open OAI.NumberTheory.Transcendence Analytic IteratedPeriods
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open Disk.Shore
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
variable {W : Hall} {M : AffineCompactification W.A} {a : ℕ} (A : PencilModel W M a)
    (x : A.Q.H.Mark)
local notation "F₀" => A.alongFiber x
local notation "Y₀" => ambient (M.baseChange A.F.ψ)

variable [CManifold ((A.alongFiber x).X.pt (A.alongFiber x).s)]
    [CManifold ((A.alongFiber x).total.pt (A.alongFiber x).s)]
    (L : Fiber.Mask (A.alongFiber x))
    (P : LogPole ((A.alongFiber x).X.pt (A.alongFiber x).s))

theorem off_exponential (hp : ∀ x', P.r x' = 0 ↔ x' ∈ (F₀).bdry) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ h : A.Q.C.Good x (Complex.I*y),
      L.OffPole P (A.fixedMap x h) (Real.exp (-c*y)) := by
  have pr := projective (M.baseChange A.F.ψ)
  have : IsProjective (family (Y₀)).π :=
    IsProjective.of_isPullback ((Y₀).cart (Sp.map Polynomial.C)).pb pr
  have := IsProjective.isProper (family (Y₀)).π
  let l : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ atTop
  let D (t : ℝ × ℝ) (p : A.ray x t.2) := A.seatBack x (A.raySeat x t.2 p)
  let test (t : ℝ × ℝ) (p : A.ray x t.2) := D t p ∉ L.U →
    P.r ((F₀).down.an (F₀).s (D t p)) ≤ Real.exp (-t.1*t.2)
  have ht : Tendsto Prod.snd l atTop := tendsto_snd
  have hc : Tendsto Prod.fst l (𝓝 0) :=
    (show Tendsto Prod.fst l (𝓝[>] 0) from tendsto_fst).mono_right nhdsWithin_le_nhds
  have hq := ((A.continuous_curvePoint x).tendsto 0).comp ((Off.clock_zero A.Q.nz).comp ht)
  have h : ∀ᶠ t in l, ∀ p, test t p := by
    refine Off.eventually_proper hq (family (Y₀)).π.isProperMap_pt
      (fun t => A.rayLift x t.2) (fun t => A.ray_base x t.2) test ?_
    intro J L' _ t d w hw htl h
    exact A.exp_net x L P hp L' (Prod.snd ∘ t) d w hw (ht.comp htl) h (hc.comp htl)
  obtain ⟨S,hs,T,hT,sub⟩ := mem_prod_iff.mp h
  obtain ⟨c,hcs,pc⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ S from hs).and
    (show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin)).exists
  refine ⟨c,pc,?_⟩
  filter_upwards [hT] with t ht' good y
  have hy : test (c,t) ⟨y,good⟩ := sub (show (c,t) ∈ S ×ˢ T from ⟨hcs,ht'⟩) ⟨y,good⟩
  unfold test D at hy
  rw [A.ray_back] at hy
  exact hy

#print axioms off_exponential
end AbsoluteHodge.Bridge.Affine.Pencil.PencilModel
