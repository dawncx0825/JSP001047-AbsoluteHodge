module
public import Bridge.K1Sites

/-! Uniform height accounts for the actual stage, with one rate choice
per route, before the order, budget or place list is specified. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Schanuel.MovingFlags Filter Topology
variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι} {a : ι → Hour V I}
    {m : Stage V} {norm : Bool}

private lemma scheduled (k : LogScale u) (ctrl : ControlledChoices a u m norm) :
    ∃ rw : ℝ, 0 < rw ∧ ∀ g : RouteSelection V, ∃ R : Rates V,
      (∀ᶠ n in u, (a n).Anchored m g.O ∧ (a n).Interested g) →
      ∀ t : Tent V, t.g = g → t.rw ≤ rw → t.rs ≤ R.rs →
      UniformRun k a t (fun t => Ledger R t) := by
  obtain ⟨T₀,start⟩ := guidance V
  obtain ⟨M₀,hm₀,center₀⟩ := ((eventually_ge_atTop 0).and (center_bound ctrl T₀)).exists
  obtain ⟨rw,hrw,unit,enter⟩ := start M₀ hm₀
  refine ⟨rw,hrw,fun g => ?_⟩
  obtain ⟨T,c,_,reserve⟩ := enter g.vertices g.beats
  obtain ⟨M,hm,center,sit⟩ := ((eventually_ge_atTop 0).and
    ((center_bound ctrl T).and (sites_bound (I := I) m g))).exists
  obtain ⟨R,book⟩ := reserve M hm
  refine ⟨R,fun interested t ht hwt hst =>
    uniform_accounts (T := T) (c := c) k a t (hwt.trans unit) hst ?_⟩
  subst g
  filter_upwards [interested,center₀,center] with i hi h₀ h n L B ok cost
  have clear := clean_sites hi.1 hi.2
  have box : ∀ σ, (a i).watched t.g σ →
      Center (a i) T₀ M₀ σ ∧ Center (a i) T M σ ∧ Sit (a i) t.g.vertices M σ := by
    rintro _ ⟨j,p,hp,rfl⟩
    exact ⟨h₀ j p,h j p,sit _ hi.1 j p hp⟩
  obtain ⟨st,pay⟩ := book (a i) clear _ box n _ L B rfl ok cost
  exact ⟨st,pay.reeds,pay.cash,fun h _ _ hs nz hz => pay.bloom h hs nz (hz.trans_le hwt),pay.still⟩

omit [Digit] in
theorem fixed_abacus : FixedAbacus := by
  intro _ V _ I ι _ _ u k a m norm ctrl
  obtain ⟨rw,hrw,ok⟩ := scheduled k ctrl
  choose R h using ok
  refine ⟨R,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hrw)] with w hw g _ interested
  refine Eventually.of_forall fun C => ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (R g).rs_pos)] with s hs
  intro t _ e f _ ht _
  change UniformRun k a t (fun y => Ledger (R t.g) y)
  rw [ht]
  exact h g interested t ht (e.trans_le (le_of_lt hw)) (f.trans_le (le_of_lt hs))

omit [Digit] in
theorem abacus : Abacus := by
  intro _ V _ I ι _ _ u k a m norm ctrl
  obtain ⟨R,all⟩ := fixed_abacus k a m norm ctrl
  filter_upwards [all] with w hw g fit interested
  filter_upwards [hw g fit interested] with C hc
  filter_upwards [hc] with s hs t hm he hf hn hg hd D B fixed joint
  filter_upwards [hs t hm he hf hn hg hd D B fixed joint] with N hN
  exact hN.mono fun i hi => ⟨R t.g,hi⟩

end AbsoluteHodge.Bridge.K1
