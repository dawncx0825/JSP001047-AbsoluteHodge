module
public import Bridge.ScreenPPStripes

/-! Transport profiles and verify the small-distance hypothesis along each antidiagonal. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

open Grid
open scoped Alphabet Topology

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {K : LogScale B.U} {P : PairGauge}
    {N : ℕ} {speed : ℕ → ℝ} {W : Square B t}
    {i j : ℤ × ℤ} {θ : ℝ}

lemma cheap_diag [FullBand.Core] (tr : B.Trace K) (g : Grid.Core P K N speed W)
    (h : Diag N i j) : Cheap P K (W.raw i) (W.raw j) := by
  obtain ⟨b, hb⟩ := g.uniform
  refine ⟨g.good h.left, g.good h.right, ⟨b, hb _ h.left⟩, ⟨b, hb _ h.right⟩,
    (g.speed_pair h.left h.right).mono (fun _ hx => ⟨_, hx⟩), g.energy h, ?_⟩
  have d : B.eval (fun k => dist (W.raw i k) (W.raw j k) ^ 2) =
      algebraMap ℝ _ (2 * t.width ^ 2) :=
    ((g.shows h.left).sq (g.shows h.right)).trans (g.sq_diag h)
  have he := (tr.weight_tendsto.mul (B.eval_tendsto_iff.mp d)).sqrt
  rw [zero_mul, Real.sqrt_zero] at he
  refine he.congr fun k => ?_
  rw [← mul_assoc, ← pow_two, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (tr.weight_pos k).le dist_nonneg), tr.weight, div_eq_mul_inv, mul_comm]

variable [Lens] [Nesting]

lemma profile_along (tr : B.Trace K) (g : Grid.Core P K N speed W)
    (rank : RankTwo B P K) (hi : In N i) (hj : In N j) (e : total i = total j)
    (h : (W.node i).Profile θ) : (W.node j).Profile θ := by
  rw [sides_profile tr] at h ⊢
  refine (along_same (fun k => (W.node k).Sides θ) hi ?_ hj e).mp h
  intro k l d _
  have r := rank (g.good d.left) (g.good d.right)
    ⟨_, g.speed_pair d.left d.right⟩ (g.energy d)
  apply propext
  constructor
  · intro s J a b box
    have v := r J box.narrow_word
    exact ⟨fun hh => (v _ (.inl rfl)).mp ((s box).1 hh),
           fun hh => (v _ (.inr rfl)).mp ((s box).2 hh)⟩
  · intro s J a b box
    have v := r J box.narrow_word
    exact ⟨fun hh => (v _ (.inl rfl)).mpr ((s box).1 hh),
           fun hh => (v _ (.inr rfl)).mpr ((s box).2 hh)⟩

lemma profile_pair (tr : B.Trace K) (g : Grid.Core P K N speed W)
    (rank : RankTwo B P K) {m z p q : ComplexBand B t Unit}
    (mark : Mark W m z p q) (ctr : Center m z p q) :
    (∀ ⦃i⦄, In N i → total i = 0 → (W.node i).Profile 0) ∧
    (∀ ⦃i⦄, In N i → total i = 2 → (W.node i).Profile (-1)) := by
  have hm : (W.node (0,0)).Profile 0 := mark.marker_eq.symm ▸ ctr.profile
  have hi := in_zero N
  have hj := in_one_one g.size
  obtain ⟨J, hJ, r⟩ := ctr.band
  rw [← mark.marker_eq, ← mark.red_eq] at r
  have hz : (W.node (1,1)).Profile (-1) := by
    refine next_profile tr hm (g.mono hi hj (by decide)) ?_ hJ r
    rw [g.length_sub hj hi]
    congr 1
    norm_num [Nat.card_prod, Grid.total, mul_comm]
  exact ⟨fun _ h e => profile_along tr g rank hi h (by rw [e]; rfl) hm,
    fun _ h e => profile_along tr g rank hj h (by rw [e]; rfl) hz⟩

end AbsoluteHodge.Bridge.PP
