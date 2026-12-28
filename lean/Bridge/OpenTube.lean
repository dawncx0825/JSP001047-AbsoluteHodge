module
public import Bridge.OpenMatch
public import Bridge.CuspTubeRealize

/-! A compactly supported representative read on an open neighborhood
of an arbitrary boundary gives the required relative class in the tube. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact
open OAI.NumberTheory.Transcendence Analytic Form Betti
open Filter Set Topology
open TopologicalSpace (MetrizableSpace)
set_option maxHeartbeats 2000000
variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    {i : ℤ} {B : Set X} {U : Set Y} {S : Set U} {a : Form Y}

theorem OpenMatch.tube [CManifold X] [MetrizableSpace X]
    [CManifold Y] [MetrizableSpace Y] (ho : IsOpen U) (hr : IsOpen S)
    {σ : C(X,U)} {m : C(B,S)} (hs : ∀ x, SmoothAt σ x)
    (sq : σ.comp (subVal B) = (subVal S).comp m)
    (ca : ∀ x ∈ U, (d a).ZeroAt x) (za : ∀ x : S, a.ZeroAt x.val.val)
    {x : subH ℂ B i}
    (h : OpenMatch x (pullGlobal ((subVal U).comp σ) (fun z => (hs z).subtype_val) a)) :
    ∃ y : subH ℂ S i, relPullH ℂ (subVal B) (subVal S) σ m sq i y = x ∧
      ∀ {Z : Type} [TopologicalSpace Z] [Plots Z] (b : C(Z,U)) (hb : ∀ z, SmoothAt b z),
        (restrictSmooth ℂ Z).H i (pullH ℂ b i (πH ℂ (subVal S) i y)) =
          integralClass i (pullGlobal ((subVal U).comp b) (fun z => (hb z).subtype_val) a) := by
  have : CManifold U := cManifold_subtype ho
  have : CManifold S := cManifold_subtype hr
  have sub : B ⊆ σ ⁻¹' S := by
    intro z hz
    have e : σ z = (m ⟨z,hz⟩).val := DFunLike.congr_fun sq ⟨z,hz⟩
    change σ z ∈ S
    rw [e]
    exact (m ⟨z,hz⟩).property
  obtain ⟨V,op,l,r,u,e,hu⟩ := h.within (hr.preimage σ.continuous) sub
  have : CManifold V := cManifold_subtype op
  let g := subMap σ (show MapsTo σ V S from r)
  have hg : ∀ z, SmoothAt g z := fun _ => regAt_subtype.mpr ((hs _).comp regAt_subtype_val)
  have eq : σ.comp (subVal V) = (subVal S).comp g := rfl
  unfold Records at hu
  rw [← pull_global_comp hs (fun _ => regAt_subtype_val) (fun z => (hs z).subtype_val)
    (show (subVal U).comp σ = _ from rfl)] at hu
  obtain ⟨y,hy,ey⟩ := tube_integration hs hg eq (clear_restriction ca) (clear_side za) hu
  have mg : g.comp (subIncl l) = m :=
    ContinuousMap.ext fun v => Subtype.ext (DFunLike.congr_fun sq v)
  refine ⟨y,?_,?_⟩
  · rw [← e,← hy,sidePull]
    subst m
    exact (relPullH_comp_apply ℂ (subVal B) (subVal V) (.id X) (subIncl l) rfl
      (subVal S) σ g eq y).symm
  · intro Z _ _ b hb
    rw [ey b hb,pull_global_comp hb (fun _ => regAt_subtype_val)
      (fun z => (hb z).subtype_val) (show (subVal U).comp b = _ from rfl)]

#print axioms OpenMatch.tube
end AbsoluteHodge.Bridge.Disk.Shore.Compact
