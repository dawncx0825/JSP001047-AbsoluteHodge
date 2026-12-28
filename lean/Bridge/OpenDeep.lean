module
public import Bridge.OpenCompare
public import Bridge.OpenFactors
public import Bridge.OpenDeepForms
public import Bridge.OpenTower

/-! Realize a compactly supported weight bound by a primitive on the
ambient variety together with successive primitives on the strata. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Set
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti IteratedPeriods
set_option maxHeartbeats 1800000
set_option quotPrecheck false
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H
variable {K : Type} [Field K] [Geo.Mixed] {s : K →+* ℂ} {n : ℤ} {k : ℕ}

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Cube ι ⥤ SchFT K}
    {D : ι → (X.obj Cube.empty).X.IdealSheafData}
    (h : Cube.IsClosedCube X D) (hs : (X.obj Cube.empty).π.SNC D)
    (hp : IsProjective (X.obj Cube.empty).π)
    {Z : SchFT K} {f : Z ⟶ X.obj Cube.empty}
local notation "j" => f.an (Sp.pt s)
include h hs hp
theorem axis_weight (cl : IsClosedImmersion f.hom) (hf : Cube.Factors X f)
    {u : (Cell.pair f).HB (Sp.pt s) ℂ n} {x : subH ℂ (range (j)) n}
    (e : fromSub ℂ (j) (Subset.refl _) n x = pairB (Sp.pt s) ℂ n f u)
    {α : Form ((X.obj Cube.empty).pt (Sp.pt s))} (da : α.HasDeg n)
    (matchα : OpenMatch x α) (hk : 0 < k) (weight : u ∈ (Cell.pair f).W s ℂ n (n-k)) :
    ∃ γ, Equations X (Sp.pt s) n k α γ := by
  have : Mono f := SFT.mono_of_hom f
  obtain ⟨cb,hb⟩ := matchα.integral (smoothAtAn (Sp.pt s) f)
  rw [e] at hb
  obtain ⟨a,aa,ca,ea,ha⟩ := compare_integral hf matchα.1 cb hb
  have hw := pullB_mem_W (Cube.toPair X f hf) weight
  obtain ⟨y,hy⟩ := primitive_low (A := Cube.cell X) (s := s) (n := n)
    k (h.smooth hs) (h.projective hp) (fun i => by rw [Cube.cell_deg]; exact Int.natCast_nonneg _)
    hw le_rfl ca ha
  exact ⟨_,equations_of_low hk da aa ea y hy⟩
end

variable {R : Type} [CommRing R] (M : AffineCompactification R) (v : R →+* K)
local notation "f₀" => boundBC M v
local notation "N" => M.baseChange v

theorem base_weight {u : (Cell.pair (f₀)).HB (Sp.pt s) ℂ n}
    {x : subH ℂ (range ((f₀).an (Sp.pt s))) n}
    (e : fromSub ℂ ((f₀).an (Sp.pt s)) (Subset.refl _) n x = pairB (Sp.pt s) ℂ n (f₀) u)
    {α : Form ((N).bar.pt (Sp.pt s))} (da : α.HasDeg n)
    (matchα : OpenMatch x α) (hk : 0 < k) (weight : u ∈ (Cell.pair (f₀)).W s ℂ n (n-k)) :
    ∃ γ, Equations (N).cube (Sp.pt s) n k α γ := by
  letI := (N).ft
  exact axis_weight (X := (N).cube) (f := f₀) (s := s) (n := n) (k := k) (u := u) (x := x)
    (α := α) (N).isClosedCube (N).snc (N).projective (boundBC_closed M v)
    (boundBC_factors M v) e da matchα hk weight

#print axioms base_weight
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
