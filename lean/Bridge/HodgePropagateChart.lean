module
public import Bridge.HodgePropagateVaries
public import Bridge.HodgePropagateEquations
public import Bridge.CurveLine

/-! A smooth projective family over an étale cover of an affine open
of the line has Hodge charts for every base embedding. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk
open OAI.NumberTheory.BirchSwinnertonDyer BSD Plate Sing Topology Filter
open scoped BSD.Common.Analytic

open Common Polynomial
variable {k R : Type} [Field k] [CommRing R] {a : k →+* R}
    {Z : QP R} (hZ : Z.Proj) (s : k →+* ℂ)

include hZ in
theorem line_varies (f : k[X]) (b : Localization.Away f →+* R) (hb : b.IsEtCover)
    (he : b.comp ((algebraMap k[X] (Localization.Away f)).comp (algebraMap k k[X])) = a)
    {U : Set ℂ} (hU : IsOpen U) (i : U → (Sch.spec a).pt s) (hi : Continuous i)
    (hx : ∀ w : U, (i w).1 (b (algebraMap k[X] (Localization.Away f) X)) = w.val) :
    Varies Z ((Param.spec a s).pull i hi) := by
  apply varies_sheet hZ _ b hb hU
  apply Param.onLine _ f s _ hx
  intro w c
  exact (RingHom.congr_fun (congrArg (i w).1.comp he) c).trans (RingHom.congr_fun (i w).2 c)

include hZ in
theorem line_charts [OpenLC ((Sch.spec a).pt s)] (h : OverLine k a) :
    HasCharts Z (Param.spec a s) := by
  obtain ⟨f,b,_,hb,he⟩ := h
  intro x
  obtain ⟨U,hU,hc,i,hi,z,hz,hx⟩ := line_chart f b hb he s x
  exact ⟨U,hU,hc,i,hi,z,hz,line_varies hZ s f b hb he hU i hi.continuous hx⟩

end AbsoluteHodge.Bridge.Disk
