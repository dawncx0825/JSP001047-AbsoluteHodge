module
public import Bridge.CuspSNCMotion
public import Bridge.CuspFixedHomotopy
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Reg

/-! A single chart window supports every sufficiently small motion.
Its image lies in one compact subset of the chart. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore.SNC
open OAI.NumberTheory.Transcendence Analytic
open Set Filter Metric Topology
open TopologicalSpace (Opens)
open scoped ContDiff NNReal
set_option maxHeartbeats 2500000
variable {X E : Type} [TopologicalSpace X] [Plots X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E] (M : Motion E) (e : Chart X E)

structure Window where
  U : Opens X
  k : Set E
  δ : ℝ
  pos : 0 < δ
  sub : (U : Set X) ⊆ e.source
  cmp : IsCompact k
  inside : k ⊆ e.target
  moves : ∀ ⦃u : ℝ⦄, 0 < u → u ≤ δ → ∀ ⦃t⦄, t ∈ uIcc (0:ℝ) 1 →
    ∀ ⦃x⦄, x ∈ U → M.move u (t,e x) ∈ k

theorem exists_window {x : X} (hx : x ∈ e.source) :
    ∃ W : Window M e, x ∈ W.U := by
  obtain ⟨r,p,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  obtain ⟨U,hU,h⟩ := TopSite.exists_open_forall
    ((e.open_source.eventually_mem hx).and
      ((e.continuousAt hx).eventually (ball_mem_nhds (e x) (half_pos p))))
  refine ⟨⟨U,closedBall (e x) r,(r/2)/(M.K+1),by positivity,fun y hy => (h y hy).1,
    isCompact_closedBall ..,s,?_⟩,hU⟩
  intro u pu hu t ht y hy
  have du := (le_div_iff₀ (by positivity : 0 < (M.K:ℝ)+1)).mp hu
  have l : dist (e y) (e x) < r/2 := (h y hy).2
  exact mem_closedBall.mpr ((dist_triangle _ (e y) _).trans
    ((add_le_add (M.move_dist pu ht _) l.le).trans (by nlinarith)))

namespace Window
variable {M e} (W : Window M e) {u : ℝ}

def deform (M : Motion E) (e : Chart X E) (u : ℝ) : ℝ × X → X :=
  e.symm ∘ M.move u ∘ Prod.map id e

theorem hom (pu : 0 < u) (hu : u ≤ W.δ) :
    Cylinder W.U ⊤ 0 1 (deform M e u) := by
  intro t ht x hx
  have h : SmoothAt (Prod.map (id : ℝ → ℝ) e) (t,x) :=
    regAt_fst.prodMk ((e.smoothAt (W.sub hx)).comp (f := Prod.snd) regAt_snd)
  refine ⟨?_,trivial⟩
  exact (e.symm.smoothAt (W.inside (W.moves pu hu ht hx))).comp
    (f := M.move u ∘ Prod.map id e) (x := (t,x))
    ((smoothAt_of_contDiff (M.move_smooth u)).comp (f := Prod.map id e) (x := (t,x)) h)

theorem start (u : ℝ) {x} (hx : x ∈ W.U) : deform M e u (0,x) = x := by
  simpa [deform] using e.left_inv (W.sub hx)

end Window
#print axioms exists_window
#print axioms Window.hom
end AbsoluteHodge.Bridge.Disk.Shore.SNC
