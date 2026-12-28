module
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat
public import Bridge.OpenDepth
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof

/-! Realize a high-degree diagram class by smooth forms supported in
the same diagram degrees, by integrating on the truncated diagram. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti
set_option maxHeartbeats 1500000
attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H
variable {K : Type} [Field K] {s : K →+* ℂ} {n w : ℤ}
    {A : Cell (SchFT K)}
set_option quotPrecheck false
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)
local notation "Q" => formsVia AF

theorem integration_on_cell (sm : ∀ i, Smooth (A.X i).π) :
    (A.cohNat (viaIntegration AF)).Qiso := by
  let := SmoothResolution.assemblyStep
  apply A.qiso_cohNat
  intro i
  have := sm i
  obtain ⟨_,_⟩ := drGood_an s (Y := A.X i)
  exact Form.integration_qiso (X := (AF).obj (A.X i))

theorem high_form (c : A.Cut) (sm : ∀ i, Smooth (A.X i).π)
    (y : c.high.HB (Sp.pt s) ℂ n) :
    ∃ z : (A.coh (Q)).E n, (A.coh (Q)).Cycle z ∧ (∀ i : c.Lo, ∀ q, z.val i.val q = 0) ∧
      (A.cohNat (viaIntegration AF)).H n ((A.coh (Q)).cl z) =
        (A.cohNat (viaRestrictSmooth AF ℂ)).H n (pullB (Sp.pt s) ℂ n c.proj y) := by
  obtain ⟨u,hu⟩ := (integration_on_cell (A := c.high) (s := s)
    (fun i => sm i.val) n).surjective ((c.high.cohNat (viaRestrictSmooth AF ℂ)).H n y)
  obtain ⟨v,hv,rfl⟩ := Cx.cl_surj u
  refine ⟨(Cell.pull (Q) c.proj).f n v,hv.map _,c.val_pull_proj_lo (Q) v,?_⟩
  have g := congrArg ((Cell.pull (smoothVia AF ℂ) c.proj).H n) hu
  erw [Cx.square_H_apply (cohNat_naturality (viaIntegration AF) c.proj),
    Cx.square_H_apply (cohNat_naturality (viaRestrictSmooth AF ℂ) c.proj),
    Cx.Hom.H_cl _ hv] at g
  exact g

theorem primitive_low [Geo.Mixed] (k : ℕ) (sm : ∀ i, Smooth (A.X i).π)
    (pr : ∀ i, IsProjective (A.X i).π) (lo : ∀ a, 0 ≤ A.deg a)
    {x : A.HB (Sp.pt s) ℂ n} (hx : x ∈ A.W s ℂ n w) (hw : w ≤ n - k)
    {a : (A.coh (Q)).E n} (ha : (A.coh (Q)).Cycle a)
    (e : (A.cohNat (viaIntegration AF)).H n ((A.coh (Q)).cl a) =
      (A.cohNat (viaRestrictSmooth AF ℂ)).H n x) :
    ∃ y : (A.coh (Q)).E (n-1), ∀ i, A.deg i < k → ∀ q,
      ((A.coh (Q)).d (sub_add_cancel n 1) y).val i q = a.val i q := by
  obtain ⟨u,rfl⟩ := weight_high k sm pr lo hx hw
  obtain ⟨z,hz,low,ez⟩ := high_form (A.through ((k:ℤ)-1)) sm u
  have eq := (integration_on_cell (s := s) sm n).injective (e.trans ez.symm)
  obtain ⟨y,hy⟩ := (Cx.cl_eq_cl ha hz).mp eq
  refine ⟨y,?_⟩
  intro i hi q
  have g : (A.through ((k:ℤ)-1)).keep i := by change A.deg i ≤ (k:ℤ)-1; omega
  have zi : z.val i q = 0 := low ⟨i,g⟩ q
  rw [hy,Cell.val_sub,zi,sub_zero]

#print axioms primitive_low
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
