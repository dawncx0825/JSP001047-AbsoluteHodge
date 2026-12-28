module
public import Bridge.ScreenPPRungs
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Conjugation
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Near

/-! Shifted distances between two paths are constant. This determines squared distances on consecutive vertices and reversal by conjugation. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open LimitStates Filter SweepEstimates
open scoped Kinetic Compass

attribute [local instance] FullBandLaws.holds

lemma constant_chain {Y : Type*} (f : ℤ → Y) (h : ∀ j, f j = f (j+1)) (j : ℤ) :
    f j = f 0 := by
  induction j using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (h _).symm.trans ih
  | pred i ih =>
    rw [h, sub_add_cancel]
    exact ih

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {o : Oven B}
    {t : Therm} {a : Activation B} {P : PairGauge}

lemma shift_sq {x y u v : ComplexBand B t Unit}
    (h : u.D v = algebraMap ℝ _ t.width) (g : v.D u = algebraMap ℝ _ t.width)
    (hu : ∀ s : ℝ, 0 ≤ s → x.Dshift s y = u.Dshift s v)
    (hv : ∀ s : ℝ, 0 ≤ s → y.Dshift s x = v.Dshift s u) : x.sq y = u.sq v := by
  have local' : Obj.Neighbor u.full v.full := by
    refine ⟨⟨t.width, ?_⟩, ⟨t.width, ?_⟩⟩ <;>
      simp only [FullBand.full_D, h, g, B.below_real, le_refl]
  rw [← B.below_eq, ← FullBand.full_sq, ← FullBand.full_sq]
  apply Obj.sq_of_D_shift local'
  · intro s hs
    rw [FullBand.full_Dshift _ _ hs, FullBand.full_Dshift _ _ hs, hu _ hs]
  · intro s hs
    rw [FullBand.full_Dshift _ _ hs, FullBand.full_Dshift _ _ hs, hv _ hs]

variable [Compass] [∀ i, (B.arena i).Spry] {x y : ℤ → ComplexBandFamily B t Unit}
  {u v : ComplexBandFamily B t Unit}

def Costs (o : Oven B) (P : PairGauge) (x : ℤ → ComplexBandFamily B t Unit) :=
  ∀ i, Sweepable P B.U o.k (x i) (x (i+1))

lemma shift_line (hp : Vec.Matches P) (tr : B.Trace o.K)
    (hx : Costs o P x) (hy : Costs o P y) {s : ℝ} (hs : 0 ≤ s) (j : ℤ) :
    (x j).obj.Dshift s (y j).obj = (x 0).obj.Dshift s (y 0).obj :=
  constant_chain (fun i => (x i).obj.Dshift s (y i).obj)
    (fun i => (hx i).Dshift hp (Soil.of_trace tr) (hy i) hs) j

lemma dual_edge (hp : Vec.Matches P) (tr : B.Trace o.K)
    (h : Sweepable P B.U o.k u v) : Sweepable P B.U o.k v.conj u.conj := by
  have dual {f : ComplexBandFamily B t Unit} (g : Nest B.U o.k f) : Nest B.U o.k f.conj := by
    obtain ⟨b,hb⟩ := g
    obtain ⟨c,hc⟩ := StateSpace.conj_close (I := Unit) t.width b
    exact ⟨c,hb.mono (fun _ e => ⟨StateSpace.Maxwell.conj e.1, hc le_rfl e.2⟩)⟩
  refine h.lift hp (Soil.of_trace tr) (dual h.right) (dual h.left) ?_
  exact fun _ e => ⟨Vec.Laws.domains.edge.turn e,
    ((Vec.Laws.atA hp).turn (Vec.Meter.formulas.arc_of e)).le⟩

lemma reverse_path (hp : Vec.Matches P) (tr : B.Trace o.K)
    (hx : Costs o P x) (h : (x 1).obj.conj = (x 0).obj) (i : ℤ) :
    (x i).obj.conj = (x (1-i)).obj := by
  let y : ℤ → ComplexBandFamily B t Unit := fun j => (x (1-j)).conj
  have hy : Costs o P y := by
    intro j
    have e := dual_edge hp tr (hx (1-(j+1)))
    rw [show 1-(j+1)+1 = 1-j by ring] at e
    exact e
  have eq (j : ℤ) : (y j).obj = (x (1-j)).obj.conj :=
    (hx _).left.good.shows.conj.eq
  have hy0 : (y 0).obj = (x 0).obj := by rw [eq,sub_zero,h]
  have e : (y i).obj = (x i).obj := by
    apply le_antisymm
    · rw [FullBand.le_iff, ← FullBand.Dshift_zero, shift_line hp tr hy hx le_rfl,
        hy0, FullBand.Dshift_zero, FullBand.D_self]
    · rw [FullBand.le_iff, ← FullBand.Dshift_zero, shift_line hp tr hx hy le_rfl,
        hy0, FullBand.Dshift_zero, FullBand.D_self]
  rw [← e, eq, FullBand.conj_conj]

end AbsoluteHodge.Bridge.PP
