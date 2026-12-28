module
public import Bridge.OpenNat
import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI
public import Bridge.OpenArbitrary
public import Bridge.OpenCube

/-! The boundary can be singular here. Restrict an integral identity
on an open neighborhood to its smooth simplices and then to the
intersection cube. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open AlgebraicGeometry CategoryTheory Opposite Set
open OAI.NumberTheory.Transcendence Cell Geo Analytic PlotCat Betti
set_option maxHeartbeats 500000

theorem OpenMatch.integral {X D : Type} [TopologicalSpace X] [Plots X]
    [TopologicalSpace D] [Plots D] {i : ℤ} {α : Form X} {f : C(D,X)}
    (hf : ∀ z, SmoothAt f z) {x : subH ℂ (range f) i} (h : OpenMatch x α) :
    Form.pullGlobal f hf α = Form.d (0 : Form D) ∧
    (relRestrictSmooth ℂ f hf).H i (fromSub ℂ f (Subset.refl _) i x) =
      Form.relIntegralClass f hf i α 0 := by
  obtain ⟨ca,V,op,s,u,rfl,z,r⟩ := h
  have cb : Form.pullGlobal (subVal V) (fun _ => regAt_subtype_val) α = Form.d (0 : Form V) := by
    rw [map_zero]
    exact Form.ext_of_eqAt fun v _ => pull_global_zero (f := subVal V) (fun _ => regAt_subtype_val)
      (y := v) (z _ v.property)
  constructor
  · rw [map_zero]
    exact Form.ext_of_eqAt fun y _ => pull_global_zero hf (z _ (s (mem_range_self y)))
  · have hg : ∀ z, SmoothAt (toSub f s) z := fun z => regAt_subtype.mpr (hf z)
    have a := pull_relative_integral hf (f := ContinuousMap.id X)
      (fun _ => regAt_id) hg rfl ca cb r
    have id : Form.pullGlobal (ContinuousMap.id X) (fun _ => regAt_id) α = α :=
      Form.pull_id _
    rw [id,map_zero] at a
    exact (congrArg ((relRestrictSmooth ℂ f hf).H i)
      (fromSub_forget f (Subset.refl _) s u)).trans a

namespace Axis
variable {K : Type} [Field K] {s : K →+* ℂ} {n : ℤ}
    {ι : Type} [LinearOrder ι] [Fintype ι] {X : Cube ι ⥤ SchFT K}
    {Z : SchFT K} {f : Z ⟶ X.obj Cube.empty} [Mono f]
set_option quotPrecheck false
local notation "AF" => SFT.anPlotFunctor (Sp.pt s)
local notation "Q" => formsVia AF
local notation "j" => f.an (Sp.pt s)

theorem compare_integral (hf : Cube.Factors X f)
    {u : (Cell.pair f).HB (Sp.pt s) ℂ n}
    {α : Form ((X.obj Cube.empty).pt (Sp.pt s))}
    (ca : Form.d α = 0)
    (cb : Form.pullGlobal (j) (smoothAtAn _ f) α = Form.d (0 : Form (Z.pt (Sp.pt s))))
    (he : (relRestrictSmooth ℂ (j) (smoothAtAn _ f)).H n (pairB (Sp.pt s) ℂ n f u) =
      Form.relIntegralClass (j) (smoothAtAn _ f) n α 0) :
    ∃ a : T X (Q) n, Ambient a ∧ ((Cube.cell X).coh (Q)).Cycle a ∧
      a.val Cube.empty n = Form.term n α ∧
      ((Cube.cell X).cohNat (viaIntegration AF)).H n (((Cube.cell X).coh (Q)).cl a) =
        ((Cube.cell X).cohNat (viaRestrictSmooth AF ℂ)).H n
          (pullB (Sp.pt s) ℂ n (Cube.toPair X f hf) u) := by
  have cy := Form.cycle_relTerm n ca cb
  have z : Cx.fiber.snd (Form.relTerm (j) (smoothAtAn _ f) n α 0) = 0 :=
    map_zero (Form.term (n-1))
  exact compare_pair hf (viaIntegration AF) (viaRestrictSmooth AF ℂ) u
    (Form.relTerm (j) (smoothAtAn _ f) n α 0) cy z ((Form.relIntegration_cls n ca cb).trans he.symm)

#print axioms OpenMatch.integral
#print axioms compare_integral
end Axis
end AbsoluteHodge.Bridge.Disk.Shore.Compact
