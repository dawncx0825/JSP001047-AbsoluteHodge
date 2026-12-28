module
public import Bridge.CuspTubeActual
public import Bridge.ReadingCart
/-! Descent of relative periods through an analytic change of base. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Affine.Reading
open AlgebraicGeometry CategoryTheory Set Topology
open OAI.NumberTheory.Transcendence Analytic Form Betti
open Disk.Shore.Compact
set_option maxHeartbeats 1900000
variable {X D Y E : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace E] [Plots E]
    {i : ℤ} {u : C(D,X)} {v : C(E,Y)} {s : Set Y}
    {f : C(X,Y)} {g : C(D,E)} {r : C(Y,X)}
    (h : f.comp u = v.comp g) (hv : range v = s)
    (left : r.comp f = ContinuousMap.id _) (right : f.comp r = ContinuousMap.id _)

include left in
theorem inv_sq : r.comp (f.comp u) = u.comp (ContinuousMap.id _) := by
  rw [← ContinuousMap.comp_assoc,left,ContinuousMap.id_comp,ContinuousMap.comp_id]

include left right in
theorem inverse_class (emb : IsEmbedding (f.comp u)) (im : range (f.comp u) = s)
    (x : subH ℂ s i) :
    relPullH ℂ (f.comp u) u r (.id _) (inv_sq left) i
      (relPullH ℂ u v f g h i (relPullH ℂ v (subVal s) (.id _) (subRep v s hv) rfl i x)) =
      subEquiv ℂ (f.comp u) s emb im i x := by
  have eq : (subRep v s hv).comp g = subRep (f.comp u) s im :=
    ContinuousMap.ext fun z => Subtype.ext (DFunLike.congr_fun h.symm z)
  simp only [relPullH_comp_apply,subEquiv_apply,ContinuousMap.comp_id,right]
  erw [relPullH_comp_apply]
  simp only [ContinuousMap.id_comp,eq]

include left right in
theorem inverse_period (emb : IsEmbedding (f.comp u)) (im : range (f.comp u) = s)
    {hu : ∀ x, SmoothAt u x} (hs : ∀ x, SmoothAt (f.comp u) x) (hr : ∀ x, SmoothAt r x)
    (x : subH ℂ s i) {a : Form X} (ca : d a = 0) (za : pullGlobal u hu a = 0)
    (read : (relRestrictSmooth ℂ u hu).H i
      (relPullH ℂ u v f g h i (relPullH ℂ v (subVal s) (.id _) (subRep v s hv) rfl i x)) =
      relIntegralClass u hu i a 0) :
    (relRestrictSmooth ℂ (f.comp u) hs).H i (subEquiv ℂ (f.comp u) s emb im i x) =
      relIntegralClass (f.comp u) hs i (pullGlobal r hr a) 0 := by
  rw [← inverse_class h hv left right emb im x]
  simpa only [map_zero] using pull_relative_integral hs hr (fun z => regAt_id)
    (inv_sq left) ca (za.trans (map_zero _).symm) read

#print axioms inverse_class
#print axioms inverse_period
end AbsoluteHodge.Bridge.Affine.Reading
