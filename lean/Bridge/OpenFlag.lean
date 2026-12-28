module
public import Bridge.OpenCompare
public import Bridge.OpenGamma
public import Bridge.OpenFactors

/-! Hodge filtration for a compactly supported class represented by
forms on the complement of a relative SNC divisor. The given closed
boundary may carry a different scheme structure from the union. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Set
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti IteratedPeriods
set_option maxHeartbeats 1700000
set_option quotPrecheck false
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H
variable {K : Type} [Field K] [Geo.HodgeComparison] {s : K →+* ℂ} {n p : ℤ}

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Cube ι ⥤ SchFT K}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π)
    {Z : SchFT K} {f : Z ⟶ X.obj Cube.empty}
local notation "j" => f.an (Sp.pt s)
include h hs hp
theorem axis_flag (cl : IsClosedImmersion f.hom) (hf : Cube.Factors X f)
    {u : (Cell.pair f).HB (Sp.pt s) ℂ n} {x : subH ℂ (range (j)) n}
    (e : fromSub ℂ (j) (Subset.refl _) n x = pairB (Sp.pt s) ℂ n f u)
    {α : Form ((X.obj Cube.empty).pt (Sp.pt s))} (da : α.HasDeg n)
    (matchα : OpenMatch x α) (flag : u ∈ (Cell.pair f).F s n p) :
    ∃ γ : Form ((X.obj Cube.empty).pt (Sp.pt s)), γ.HasDeg (n-1) ∧
      (α + Form.d γ).IsFil p ∧ ∀ i, along X (Sp.pt s) Cube.empty i γ = 0 := by
  have : Mono f := SFT.mono_of_hom f
  obtain ⟨cb,hb⟩ := matchα.integral (smoothAtAn (Sp.pt s) f)
  rw [e] at hb
  obtain ⟨a,aa,ca,ea,ha⟩ := compare_integral hf matchα.1 cb hb
  obtain ⟨w,hw⟩ := closed_pair_filtered h hs hp hf flag
  exact primitive h hs hp aa ca da ea (ha.trans hw)
end

variable {R : Type} [CommRing R] (M : AffineCompactification R) (v : R →+* K)
local notation "f₀" => boundBC M v
local notation "N" => M.baseChange v

theorem base_flag {u : (Cell.pair (f₀)).HB (Sp.pt s) ℂ n}
    {x : subH ℂ (range ((f₀).an (Sp.pt s))) n}
    (e : fromSub ℂ ((f₀).an (Sp.pt s)) (Subset.refl _) n x = pairB (Sp.pt s) ℂ n (f₀) u)
    {α : Form ((N).bar.pt (Sp.pt s))} (da : α.HasDeg n)
    (matchα : OpenMatch x α) (flag : u ∈ (Cell.pair (f₀)).F s n p) :
    ∃ γ : Form ((N).bar.pt (Sp.pt s)), γ.HasDeg (n-1) ∧
      (α + Form.d γ).IsFil p ∧ ∀ i, along (N).cube (Sp.pt s) Cube.empty i γ = 0 := by
  letI := (N).ft
  exact axis_flag (X := (N).cube) (f := f₀) (s := s) (n := n) (p := p) (u := u) (x := x)
    (α := α) (N).isClosedCube (N).snc (N).projective (boundBC_closed M v)
    (boundBC_factors M v) e da matchα flag

#print axioms axis_flag
#print axioms base_flag
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
