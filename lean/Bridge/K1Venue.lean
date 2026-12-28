module
public import Bridge.K1CircleNear

/-! The venue with normalized steps serves all finite lists at once.
Keep the arithmetic accounts together with the estimate and record
the exact choice of the common root degree. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Schanuel.MovingFlags Filter Topology

variable [Digit] {V : Chapel} {I ι : Type} {u : Ultrafilter ι}

structure Service (t : Tent V) (a : Hour V I) (k : ℝ) (D N : ℕ) (X : ℝ)
    (fixed : FixedList) : Prop extends ControlledLayouts (windEncore t I) a k D N X fixed where
  acct : Accounts t a k D N X fixed
  norm : t.normalize = true
  exact_root {J : Type} [Finite J] {b : J → TestBlocks V} (l : ∀ j, WindingLayout (b j) a)
    (h : Lineup k D l) :
    ∃ q : ArithmeticGates t l, q.e = bandRoot V k D ∧ q.HodgeEstimate (windEncore t I) k D N X fixed

theorem venue [T2Space V.T] [Finite I] [Nonempty I]
    (k : LogScale u) (a : ι → Hour V I) (m : Stage V)
    (ctrl : ControlledChoices a u m true) : Venue k a m true Service := by
  filter_upwards [abacus k a m true ctrl] with rw h g fit interested
  filter_upwards [h g fit interested,eventually_short_cut] with C hc cut
  filter_upwards [hc,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds m.size_pos)]
    with rs hs small t ht he hf norm hg hd D B fixed joint
  filter_upwards [hs t ht he hf norm hg hd D B fixed joint,eventually_gt_atTop 0] with N hn pos
  filter_upwards [hn,interested,joint.1.low,k.grows.eventually (eventually_ge_atTop 2)]
    with i acct ok low two
  subst m g C rs
  have provide {J : Type} [Finite J] {b : J → TestBlocks V}
      (l : ∀ j, WindingLayout (b j) (a i)) (h : Lineup (k.height i) D l) :=
    hodge_gates acct ok.1 ok.2 h norm small cut pos
  refine ⟨⟨ok.1,pos,two,low,?_⟩,acct,norm,fun l h => provide l h⟩
  intro J fin b l h
  obtain ⟨q,_,est⟩ := provide l h
  exact ⟨q,est⟩

end AbsoluteHodge.Bridge.K1

