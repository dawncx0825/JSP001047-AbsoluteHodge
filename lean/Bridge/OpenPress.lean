module
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import Bridge.OpenCoord
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-! Compress a neighborhood of one point into one boundary component.
The map fixes that component and preserves every other component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
open AlgebraicGeometry CategoryTheory Opposite Filter Set Topology
open OAI.NumberTheory.Transcendence Analytic
set_option maxHeartbeats 1800000

variable {Y ι : Type} [TopologicalSpace Y] [Plots Y]
structure Preserves (B : ι → Set Y) (V : Set Y) (f : Y → Y) : Prop where
  sm : ∀ z, SmoothAt f z
  stay : MapsTo f V V
  outside : ∀ z ∉ V, f =ᶠ[𝓝 z] id
  axes : ∀ j, MapsTo f (B j) (B j)

variable {S : Scheme.{0}} {X : SFT S} {s : S.pt ℂ}
    {D : ι → X.X.IdealSheafData}
def components (s : S.pt ℂ) (D : ι → X.X.IdealSheafData) (i : ι) : Set (X.pt s) :=
  {z | z.val.support ∈ (D i).support}

theorem press_one [T2Space (X.pt s)] (hs : X.π.SNC D)
    {V : Set (X.pt s)} (op : IsOpen V) (z : X.pt s) (hzv : z ∈ V)
    (i : ι) (hi : z ∈ components (X := X) s D i) :
    ∃ f : X.pt s → X.pt s, Preserves (components (X := X) s D) V f ∧
      EqOn f id (components (X := X) s D i) ∧
      ∀ᶠ y in 𝓝 z, f y ∈ components (X := X) s D i := by
  classical
  have := hs.finite
  have := hs.smooth
  obtain ⟨n,e,hz,he⟩ := (hs.sncAt z.val.support).exists_anChart (x := z)
  let I := Scheme.Hom.active z.val.support D
  let v : I := ⟨i,hi⟩
  let g : ℝ × X.pt s → (I → ℂ) × Cn n := fun p =>
    (fun j => if j = v then (1-p.1 : ℝ) • (e p.2).1 j else (e p.2).1 j, (e p.2).2)
  have fix (t : ℝ) (y) (hy : y ∈ e.source) (h : y.val.support ∈ (D i).support) :
      g (t,y) = e y := by
    obtain ⟨_,u⟩ := (he y hy i).mp h
    refine Prod.ext ?_ rfl
    funext j
    change (if j = v then (1-t : ℝ) • (e y).1 j else (e y).1 j) = (e y).1 j
    split
    · subst j; change (1-t : ℝ) • (e y).1 ⟨i,hi⟩ = (e y).1 ⟨i,hi⟩; rw [u,smul_zero]
    · rfl
  have hg (t : ℝ) (y) (hy : y ∈ e.source) : SmoothAt g (t,y) := by
    have hy' : SmoothAt (fun p : ℝ × X.pt s => e p.2) (t,y) :=
      (e.smoothAt hy).comp regAt_snd
    refine RegAt.prodMk (regAt_pi.mpr fun j => ?_) (regAt_snd.comp hy')
    have a := (regAt_apply j).comp (regAt_fst.comp hy')
    by_cases hj : j = v
    · simp only [ite_eq_left hj]
      exact (regAt_const.sub regAt_fst).smul a
    · simp only [ite_eq_right hj]
      exact a
  let U := e.target ∩ e.symm ⁻¹' V
  have hU : U ∈ 𝓝 (e z) := inter_mem (e.open_target.mem_nhds (e.map_source hz))
    ((e.symm.continuousAt (e.map_source hz)).preimage_mem_nhds (by
      rw [e.left_inv hz]; exact op.mem_nhds hzv))
  have sub : Icc (0:ℝ) 1 ×ˢ ({z} : Set (X.pt s)) ⊆ interior (g ⁻¹' U) := by
    rintro ⟨t,y⟩ ⟨_,h⟩
    change y = z at h
    subst y
    exact mem_interior_iff_mem_nhds.mpr ((hg t z hz).continuousAt.preimage_mem_nhds
      (by rw [fix t z hz hi]; exact hU))
  obtain ⟨T,W,_,ow,ht,hw,h⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior sub
  have un : e.source ∩ (W ∩ V) ∈ 𝓝 z := inter_mem (e.open_source.mem_nhds hz)
    (inter_mem (ow.mem_nhds (hw rfl)) (op.mem_nhds hzv))
  obtain ⟨b,sb,tb,_,rb,eb⟩ := exists_bump un
  let p := fun y => (b y,y)
  let f := fun y => if y ∈ e.source then e.symm (g (p y)) else y
  have away (y) (hy : y ∉ tsupport b) : f =ᶠ[𝓝 y] id := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with w hw
    change b w = 0 at hw
    by_cases hw' : w ∈ e.source
    · have g0 : g (p w) = e w := by simp [p,g,hw]
      simp only [f,ite_eq_left hw',g0,e.left_inv hw',id_eq]
    · simp only [f,ite_eq_right hw',id_eq]
  have hit (y) (hy : y ∈ tsupport b) : g (p y) ∈ U :=
    show p y ∈ g ⁻¹' U from interior_subset (h (show p y ∈ T ×ˢ W from ⟨ht (rb _),(tb hy).2.1⟩))
  have stays (y) (hy : y ∈ tsupport b) :
      ∀ j, f y ∈ components (X := X) s D j ↔
        ∃ m : z.val.support ∈ (D j).support, (g (p y)).1 ⟨j,m⟩ = 0 := by
    have r := he _ (e.map_target (hit y hy).1)
    rw [e.right_inv (hit y hy).1] at r
    unfold f
    rw [ite_eq_left (tb hy).1]
    exact r
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · apply ((e.symm_regAt (hit y hy).1).smoothAt.comp (f := g ∘ p) (x := y)
        ((hg (b y) y (tb hy).1).comp (f := p) (x := y) ((sb y).prodMk regAt_id))).congr
      exact (e.open_source.eventually_mem (tb hy).1).mono fun w hw => (ite_eq_left hw).symm
    · exact regAt_id.congr (away y hy).symm
  · intro y hy
    by_cases ha : y ∈ tsupport b
    · unfold f; rw [ite_eq_left (tb ha).1]; exact (hit y ha).2
    · rw [(away y ha).self_of_nhds]; exact hy
  · exact fun y hy => away y (fun u => hy (tb u).2.2)
  · intro j y hy
    by_cases ha : y ∈ tsupport b
    · obtain ⟨m,w⟩ := (he y (tb ha).1 j).mp hy
      refine (stays y ha j).mpr ⟨m,?_⟩
      change (if (⟨j,m⟩ : I) = v then (1-b y : ℝ) • (e y).1 ⟨j,m⟩ else (e y).1 ⟨j,m⟩) = 0
      rw [w,smul_zero,ite_self]
    · rw [(away y ha).self_of_nhds]; exact hy
  · intro y hy
    by_cases ha : y ∈ e.source
    · change (if y ∈ e.source then e.symm (g (b y,y)) else y) = y
      rw [ite_eq_left ha,fix _ _ ha hy,e.left_inv ha]
    · exact ite_eq_right ha
  · filter_upwards [eb] with y hy
    change b y = 1 at hy
    have ha : y ∈ tsupport b := subset_closure (show b y ≠ 0 from hy.symm ▸ one_ne_zero)
    refine (stays y ha i).mpr ⟨hi,?_⟩
    simp [g,p,v,hy]

#print axioms press_one
end AbsoluteHodge.Bridge.Disk.Shore.Compact.Axis
