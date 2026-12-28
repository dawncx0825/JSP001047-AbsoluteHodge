module
public import Bridge.K1RouteBase

/-! Hole avoidance and the two gap bounds, at the moving arc and at
the center. Require clearance only away from the initial node. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Set Metric Filter Topology

variable [Digit] {V : Chapel} {O : Origin V} {L : TestFamily O}
    {x : Scene V} {y : ∀ j, (V.f j).P.Y}

lemma test_node (j : V.J) (h : L.Plays x j (y j)) (k : (V.f j).I)
    {r : (L.stem j k).Run (L.point j x.1 x.2.1) (y j)} (n) :
    (V.f j).P.co (r.node n) =
    (x.1,L.node j x.1 x.2.1 k n (x.2.2 j)) := by
  have a : (V.f j).P.base (y j) = x.1 := congrArg Prod.fst h.1
  have b : (V.f j).P.z (y j) = x.2.2 j := congrArg Prod.snd h.1
  rw [MarkedLines.co_eq,r.over,r.coord,a,b]
  rfl

lemma start_clear (h : StableStart L x y) : L.Clear x 0 := by
  have sang := h.2.1
  have apart (j : V.J) (k : (V.f j).I) (n : Fin (L.stem j k).n) :
      L.node j x.1 x.2.1 k n.castSucc (x.2.2 j) ≠ L.node j x.1 x.2.1 k n.succ (x.2.2 j) := by
    obtain ⟨r,hr,_⟩ := (sang j).2 k
    have key := ((hr n).step ((r.over n.castSucc).trans (r.over n.succ).symm)).1
    rw [test_node j (sang j) k (r := r),test_node j (sang j) k (r := r)] at key
    exact key
  constructor
  · intro j k n hn d
    obtain ⟨r,_,_⟩ := (sang j).2 k
    have mem : (V.f j).P.co (r.node n) ∈ (V.f j).P.dom := (V.f j).P.mem _
    rw [test_node j (sang j) k (r := r)] at mem
    rw [L.node_swap _ _ _ _ _ _ (x.2.2 j) hn]
    exact dist_pos.mpr (((V.f j).puncturedLine ..).mp mem d)
  · intro j k n
    apply dist_pos.mpr
    have hcl := h.1.1.2 j k
    by_cases h0 : n.castSucc = 0
    · obtain ⟨b,hb⟩ := hcl.inside n.succ (Fin.succ_ne_zero _) (by
        have := hcl.long
        apply_fun Fin.val at h0
        simp only [Fin.val_castSucc,Fin.val_zero] at h0
        intro bad
        apply_fun Fin.val at bad
        simp only [Fin.val_succ,Fin.val_last] at bad
        omega)
      rw [h0,L.node_zero]
      unfold TestFamily.node
      rw [hb]
      exact (h.2.2 j b).symm
    rw [L.node_swap _ _ _ _ _ _ (x.2.2 j) (hcl.not_start _ h0),
      L.node_swap _ _ _ _ _ _ (x.2.2 j) (hcl.not_start _ (Fin.succ_ne_zero _))]
    exact apart j k n
  · intro _ j k n
    exact dist_pos.mpr (apart j k n)

private lemma dist_slack {X : Type} [TopologicalSpace X] {x : X} {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : 0 < dist (f x) (g x)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 x, δ < dist (f z) (g z) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with δ hd
  exact (hf.dist hg).continuousAt.eventually (lt_mem_nhds hd)

lemma clear_slack (h : StableStart L x y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 x, L.Clear w δ := by
  have hc := start_clear h
  have hole : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 x, ∀ j k n,
      (L.stem j k).stop n ≠ .start → ∀ d,
      δ < dist (L.node j w.1 w.2.1 k n 0) ((V.f j).hole d w.1) := by
    simp only [eventually_all]
    intro j k n hn d
    exact dist_slack (L.continuous_node _ _ _ continuous_const)
      (((V.f j).cont d).comp continuous_fst) (hc.holes j k n hn d)
  have gaps (f : V.J → Scene V → ℂ) (cf : ∀ j, Continuous (f j))
      (ok : ∀ j, L.Gaps j x.1 x.2.1 0 (f j x)) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 x, ∀ j, L.Gaps j w.1 w.2.1 δ (f j w) := by
    simp only [TestFamily.Gaps,eventually_all]
    intro j k n
    exact dist_slack (L.continuous_node _ _ _ (cf j)) (L.continuous_node _ _ _ (cf j)) (ok j k n)
  filter_upwards [hole,gaps (fun _ _ => 0) (fun _ => continuous_const) hc.gaps,
    gaps (fun j w => w.2.2 j) (fun _ => by fun_prop) (hc.at_c h.1.1.1)] with δ a b c
  filter_upwards [a,b,c] with w p q r
  exact ⟨p,q,fun _ => r⟩

end AbsoluteHodge.Bridge.K1

