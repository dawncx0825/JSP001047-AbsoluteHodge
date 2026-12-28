module
public import Bridge.K1Center

/-! The arithmetic vertices specialize to the chosen route nodes.
The tuning separation and compactness control all vertices for every
interested embedding. A single such embedding gives algebraic clearance. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Filter Topology
variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {m : Stage V} {g : RouteSelection V}

lemma vertex_read (j : V.J) (x : V.A) (hx : x ∈ g.vertices j) :
    ∃ (k : (V.f j).I) (b : g.Node j k), g.node j k b = some x := by
  unfold RouteSelection.vertices at hx
  rw [Set.Finite.mem_toFinset] at hx
  obtain ⟨⟨k,b⟩,eq⟩ := hx
  exact ⟨k,b,eq⟩

lemma vertex_at (ad : a.Anchored m g.O) {i : I} (p : a.Choice i)
    {j : V.J} {k : (V.f j).I} {b : g.Node j k} {x : V.A} (h : g.node j k b = some x) :
    p.σ (a.b x) = g.L.node j (a.stop p).t (p.σ (a.b g.key)) k b 0 := by
  obtain ⟨loc,D,hp⟩ := ad.holds p
  have zero : ‖(0:ℂ)‖ < m.size := by simpa using m.size_pos
  have center := hp.center 0 zero j
  have here := hp.lands 0 zero
  rw [ad.zero,hp.start] at center
  rw [ad.zero] at here
  have aux := (hp.shown j).aux _ here
  rw [hp.start] at aux
  unfold RouteSelection.node at h
  unfold TestFamily.node
  cases he : (g.L.stem j k).stop b <;> rw [he] at h
  · contradiction
  · cases h
    exact aux
  · cases h
    change p.σ (a.b (TiltedLaw.set _ _ - _)) = TiltedLaw.set _ _ - _
    rw [map_sub,map_sub,TiltedLaw.map,TiltedLaw.map]
    exact congrArg (_ - ·) center

private lemma node_bound (m : Stage V) (g : RouteSelection V) :
    ∀ᶠ M : ℝ in atTop, ∀ j : V.J, ∀ k : (V.f j).I, ∀ b : g.Node j k,
      ∀ w : TiltedLaw.wind, ∀ t ∈ m.S, ‖g.L.node j t w k b 0‖ ≤ M := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k =>
    eventually_all.mpr fun b => eventually_all.mpr fun w => ?_
  have cont : Continuous (fun t => g.L.node j t w k b 0) := by
    unfold TestFamily.node
    cases (g.L.stem j k).stop b with
    | start => exact continuous_const
    | aux => exact (V.f j).P.aux_cont
    | mid z => exact continuous_const.sub (g.O.continuous j)
  obtain ⟨C,hc⟩ := m.compact.exists_bound_of_continuousOn cont.continuousOn
  filter_upwards [eventually_ge_atTop C] with M hM t ht
  exact (hc t ht).trans hM

private lemma site_gap (ad : a.Anchored m g.O) {i : I} {p : a.Choice i} (hp : a.TunedIn p g)
    (j : V.J) (x : V.A) (hx : x ∈ g.vertices j) (d : V.A) (hd : d ∈ (V.f j).C.holes) :
    g.δ < ‖p.σ (a.b x) - p.σ (a.b d)‖ := by
  obtain ⟨k,b,hb⟩ := vertex_read j x hx
  have ne : (g.L.stem j k).stop b ≠ .start := by
    intro he
    unfold RouteSelection.node at hb
    rw [he] at hb
    contradiction
  have gap := (hp 0 (by simpa using g.good)).holes j k b ne ⟨d,hd⟩
  rw [vertex_at ad p hb,hole_at ad.toAdmissibleStage p j ⟨d,hd⟩,← dist_eq_norm]
  simpa only [Hour.scene,ad.zero,Key.showAt,RingHom.comp_apply] using gap

lemma sites_bound (m : Stage V) (g : RouteSelection V) :
    ∀ᶠ M : ℝ in atTop, ∀ (a : Hour V I), a.Anchored m g.O →
      ∀ i (p : a.Choice i), a.TunedIn p g → Sit a g.vertices M p.σ := by
  filter_upwards [node_bound m g,eventually_ge_atTop g.δ⁻¹] with M hM hδ a ad i p hp
  constructor
  · intro j x hx
    obtain ⟨k,b,hb⟩ := vertex_read j x hx
    rw [vertex_at ad p hb]
    exact hM j k b (g.key.showAt (p.σ.comp a.b)) _ (ad.gathered p)
  · intro j x hx d hd
    exact (inv_le_iff_one_le_mul₀ g.positive).mp hδ |>.trans
      (mul_le_mul_of_nonneg_left (site_gap ad hp j x hx d hd).le
        ((inv_nonneg.mpr g.positive.le).trans hδ))

lemma clean_sites (ad : a.Anchored m g.O) (inter : a.Interested g) : Clean a g.vertices := by
  obtain ⟨i,p,hp⟩ := inter
  refine ⟨fun j => ⟨?_,ad.ar.zero j,ad.ar.first j⟩,?_⟩
  · intro d hd ne h
    apply ne
    symm
    apply ((V.f j).centered ⟨d,hd⟩ (a.stop p).t).mp
    rw [← hole_at ad.toAdmissibleStage p j ⟨d,hd⟩]
    change p.σ (a.b d) = 0
    rw [← h,map_zero,map_zero]
  · intro j x hx d hd h
    have gap := g.positive.trans (site_gap ad hp j x hx d hd)
    simp [h] at gap

end AbsoluteHodge.Bridge.K1
