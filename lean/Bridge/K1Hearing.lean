module
public import Bridge.K1Deck
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.VertexWinding

/-! The deck transformation is obtained formally by change of frame.
A comparison with permutations on the one reference circle then
suffices to recover the full field-wide Hodge estimate. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.Presentation VolumeComparison HodgeBounds.DiagramBounds Seating CompositeHeights
open AnnularComparison Matrix Equiv MarkedSystems.Puiseux
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {B : TestBlocks V} {L : WindingLayout B a} {e : ℕ+}

lemma winding_power (cold : Perm L.C) (n : ℕ) :
    L.winding cold ^ n = L.relabelBy (fun j => (L.grip j).wind ^ n) (cold ^ n) := by
  unfold WindingLayout.winding WindingLayout.relabelBy
  rw [← map_pow]
  congr 1
  apply Prod.ext
  · funext j
    exact (map_pow (L.finger j) (L.grip j).wind n).symm
  · rfl

lemma data_wind (transport : L.MarkTransport) (tele : L.Telescope) (formal : L.FormalMatch)
    {m : L.LoopData t e} (norm : t.normalize = true)
    (ready : L.Ready m.kits t.normalize) (pinned : m.Pinned) : m.Wind := by
  intro n cold ι l v d
  have hm := (formal m (Or.inr norm) pinned n).1
  dsimp only
  rw [winding_power]
  exact (transport m.rig.score _ m.kits t.normalize t.C l v d).trans
    (tele _ _ m.kits t.normalize _ (cold ^ n) t.C l v d ready hm)

variable {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {q : ArithmeticGates t l} {k X : ℝ} {D M : ℕ} {fixed : FixedList}

def NearAtCircle (q : ArithmeticGates t l) (M : ℕ) : Prop :=
  ∃ W : ℝ, ∀ j {i : I} (p : a.Choice i), a.TunedIn p t.g → a.Acts p t.g →
    ∀ (s z : ℂ), ‖s‖ < t.rs → MarkedSystems.Puiseux.q z = t.c →
    ∀ {ι : Type} (L : ι → ℕ) (v : ι) (d : ℕ),
      (q.loopData j).IsCloseToPermutation p s (MarkedSystems.Puiseux.q (z / q.e.val))
        ((l j).beta t p s z) L v d (W - d / (M:ℝ))

def windEncore (t : Tent V) (I : Type) : Encore t I :=
  fun _ _ _ {_} {_} {_} {_} m => m.Wind

theorem estimate_of_circle (acct : Accounts t a k D M X fixed)
    (line : Lineup k D l) (he : q.e = bandRoot V k D)
    (valid : ∀ j, (q.loopData j).Valid) (wind : ∀ j, (q.loopData j).Wind)
    (near : NearAtCircle q M) : q.HodgeEstimate (windEncore t I) k D M X fixed := by
  refine ⟨he.symm ▸ acct.log,valid,?_,wind,paid_gates acct line he⟩
  obtain ⟨R,ledger⟩ := acct
  obtain ⟨st,pay⟩ := ledger.pay q.roster (line.ok q) q.e he
  obtain ⟨W,compare⟩ := near
  refine ⟨max st.H W,?_⟩
  intro j i p hp
  refine ⟨?_,?_,?_,deck_listen line pay ledger hp (wind j),?_⟩
  · intro s w h ι L v d
    have a₀ := tone_listen (j := j) line pay ledger hp h L v d
    have hlog := Real.log_nonpos (by positivity) (h.low.le.trans ledger.rw)
    have rise := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (add_le_add_right (le_max_left st.H W) ((M : ℝ) * d))
      (sub_nonneg.mpr (hlog.trans zero_le_one)))
    exact { a₀ with cost := a₀.cost.trans rise, inverse := a₀.inverse.trans rise }
  · exact fun _ _ h _ L v d => hol_listen line pay ledger hp h L v d
  · intro acts s z hs hw ι L v d
    have hw' := compare j p hp acts s z hs hw L v d
    have rise := Real.exp_le_exp.mpr (sub_le_sub_right (le_max_right st.H W) ((d:ℝ) / M))
    exact ⟨hw'.fast.trans rise,hw'.back.trans rise⟩
  · exact fun h s w _ L v d => static_listen line pay h p s w L v d

end AbsoluteHodge.Bridge.K1
