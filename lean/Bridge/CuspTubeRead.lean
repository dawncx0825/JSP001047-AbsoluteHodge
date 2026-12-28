module
public import Bridge.CuspTubeForms
public import Bridge.CuspTubeIntegration
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH

/-! The relative Betti class on an actual open tube and its restriction
to any smooth test space, expressed directly by an ambient form. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form Betti
open Filter Set Topology
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 2300000
variable {X D Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    [TopologicalSpace D] [Plots D] {u : C(D,X)} {hu : ∀ x, SmoothAt u x}
    {i : ℤ} {B : Set X} {U : Set Y} {S : Set U} {a : Form Y}

theorem clear_restriction (h : ∀ x ∈ U, (d a).ZeroAt x) :
    d (pullGlobal (subVal U) (fun _ => regAt_subtype_val) a) = 0 := by
  have e : d (pullGlobal (subVal U) (fun _ => regAt_subtype_val) a) =
      pullGlobal (subVal U) (fun _ => regAt_subtype_val) (d a) := d_pull a
  rw [e]
  exact ext_of_eqAt fun x _ => pull_global_zero (f := subVal U) (fun _ => regAt_subtype_val)
    (y := x) (h _ x.property)

theorem clear_side (h : ∀ x : S, a.ZeroAt x.val.val) :
    pullGlobal (subVal S) (fun _ => regAt_subtype_val)
      (pullGlobal (subVal U) (fun _ => regAt_subtype_val) a) = 0 := by
  exact ext_of_eqAt fun x _ => pull_global_zero (f := subVal S) (fun _ => regAt_subtype_val)
    (y := x) (pull_global_zero (f := subVal U) (fun _ => regAt_subtype_val)
      (y := x.val) (h x))

theorem read_open_tube [CManifold X] [MetrizableSpace X] [CManifold D] [MetrizableSpace D]
    [CManifold Y] [MetrizableSpace Y] (ho : IsOpen U) (hr : IsOpen S)
    (emb : IsEmbedding u) (im : range u = B)
    {σ : C(X,U)} {m : C(B,S)} (hs : ∀ x, SmoothAt σ x)
    (sq : σ.comp (subVal B) = (subVal S).comp m)
    (ca : ∀ x ∈ U, (d a).ZeroAt x) (za : ∀ x : S, a.ZeroAt x.val.val)
    {x : subH ℂ B i}
    (h : (relRestrictSmooth ℂ u hu).H i (subEquiv ℂ u B emb im i x) =
      relIntegralClass u hu i
        (pullGlobal ((subVal U).comp σ) (fun z => (hs z).subtype_val) a) 0) :
    ∃ y : subH ℂ S i, relPullH ℂ (subVal B) (subVal S) σ m sq i y = x ∧
      ∀ {Z : Type} [TopologicalSpace Z] [Plots Z] (b : C(Z,U)) (hb : ∀ z, SmoothAt b z),
        (restrictSmooth ℂ Z).H i (pullH ℂ b i (πH ℂ (subVal S) i y)) =
          integralClass i (pullGlobal ((subVal U).comp b) (fun z => (hb z).subtype_val) a) := by
  have : CManifold U := cManifold_subtype ho
  have : CManifold S := cManifold_subtype hr
  let g := m.comp (subRep u B im)
  have e : σ.comp u = (subVal S).comp g :=
    congrArg (fun t => t.comp (subRep u B im)) sq
  have hg : ∀ z, SmoothAt g z := by
    intro z
    apply regAt_subtype.mpr
    change SmoothAt ((subVal S).comp g) z
    rw [← e]
    exact (hs (u z)).comp (hu z)
  rw [← pull_global_comp hs (fun _ => regAt_subtype_val) (fun z => (hs z).subtype_val)
    (show (subVal U).comp σ = _ from rfl)] at h
  obtain ⟨y,hy,ey⟩ := tube_integration hs hg e (clear_restriction ca) (clear_side za) h
  refine ⟨y,(subEquiv ℂ u B emb im i).injective ?_,?_⟩
  · exact (relPullH_comp_apply ℂ u (subVal B) (.id _) (subRep u B im) rfl
      (subVal S) σ m sq y).trans hy
  · intro Z _ _ b hb
    rw [ey b hb,pull_global_comp hb (fun _ => regAt_subtype_val)
      (fun z => (hb z).subtype_val) (show (subVal U).comp b = _ from rfl)]

#print axioms read_open_tube
end AbsoluteHodge.Bridge.Disk.Shore.Compact
