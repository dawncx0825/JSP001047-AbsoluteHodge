module
public import OAI.NumberTheory.Transcendence.Lefschetz.SNCChart
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedPair

/-! The coordinate retraction onto one axis preserves every other
component of the SNC divisor, including higher intersections. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Filter Set Topology
open OAI.NumberTheory.Transcendence Analytic
set_option maxHeartbeats 1600000
variable {ι : Type} {S : Scheme.{0}} {X : SFT S} {s : S.pt ℂ}
    {D : ι → X.X.IdealSheafData}

theorem local_projection (hs : X.π.SNC D) (z : X.pt s) (i : ι)
    (hi : z.val.support ∈ (D i).support) :
    ∃ r : X.pt s → X.pt s, ∀ᶠ y in 𝓝 z, HolAt r y ∧
      (y.val.support ∈ (D i).support → r y = y) ∧ (r y).val.support ∈ (D i).support ∧
      ∀ j, y.val.support ∈ (D j).support → (r y).val.support ∈ (D j).support := by
  classical
  have := hs.finite
  obtain ⟨n,e,hz,he⟩ := (hs.sncAt z.val.support).exists_anChart (x := z)
  let I := Scheme.Hom.active z.val.support D
  let v : I := ⟨i,hi⟩
  let g : X.pt s → (I → ℂ) × Cn n := fun y =>
    (fun j => if j = v then 0 else (e y).1 j, (e y).2)
  have fix (y) (hy : y ∈ e.source) (h : y.val.support ∈ (D i).support) : g y = e y := by
    obtain ⟨_,u⟩ := (he y hy i).mp h
    refine Prod.ext ?_ rfl
    funext j
    change (if j = v then 0 else (e y).1 j) = (e y).1 j
    split
    · subst j; exact u.symm
    · rfl
  have hg : HolAt g z := by
    refine RegAt.prodMk (regAt_pi.mpr fun j => ?_)
      (regAt_snd.comp (f := e) (x := z) (e.regAt hz))
    by_cases hj : j = v
    · simpa only [hj,ite_true] using (regAt_const (x := z) (k := .hol) (c := (0:ℂ)))
    · simp only [ite_eq_right hj]
      exact (regAt_apply j).comp (regAt_fst.comp (f := e) (x := z) (e.regAt hz))
  have hit : g z ∈ e.target := (fix z hz hi).symm ▸ e.map_source hz
  refine ⟨e.symm ∘ g,?_⟩
  filter_upwards [e.open_source.eventually_mem hz,hg.eventually,
    hg.continuousAt.eventually (e.open_target.eventually_mem hit)] with y hy hgy ht
  have which := he _ (e.map_target ht)
  rw [e.right_inv ht] at which
  refine ⟨(e.symm_regAt ht).comp hgy,fun h => ?_,(which i).mpr ⟨hi,?_⟩,fun j h => ?_⟩
  · exact (congrArg e.symm (fix y hy h)).trans (e.left_inv hy)
  · simp [g,v]
  · obtain ⟨m,w⟩ := (he y hy j).mp h
    refine (which j).mpr ⟨m,?_⟩
    change (if (⟨j,m⟩ : I) = v then 0 else (e y).1 ⟨j,m⟩) = 0
    split <;> simp [w]

#print axioms local_projection
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
