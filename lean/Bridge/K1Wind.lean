module
public import Bridge.K1Telescope
public import Bridge.K1Valid
public import Bridge.K1MarkTransport

/-! Formal winding including the order bound, without a hypothesis
on the existence of a sheet. Only the normalized case is needed
to build the arithmetic gates below. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open scoped Alphabet

theorem formal_wind : FormalWind := by
  intro inst V I a b t L e m normal ready pinned
  refine ⟨?_, fun j => wind_order (pinned j)⟩
  intro n cold ι l v d
  have hm := (formal_match L m normal pinned n).1
  dsimp only
  rw [winding_power]
  exact (mark_transport L m.rig.score _ m.kits t.normalize t.C l v d).trans
    (telescope L _ _ m.kits t.normalize _ (cold ^ n) t.C l v d ready hm)

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {J : Type} [Finite J] {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
    {k X : ℝ} {D M : ℕ} {fixed : FixedList}

theorem winding_gates (acct : Accounts t a k D M X fixed) (ar : a.Arithmetic)
    (norm : t.normalize = true) (hi : a.Interested t.g) (line : Lineup k D l) :
    ∃ q : ArithmeticGates t l, q.e = bandRoot V k D ∧
      (∀ j, (q.loopData j).Valid ∧ (q.loopData j).Pinned ∧ (q.loopData j).Wind) ∧
      (NearAtCircle q M → q.HodgeEstimate (windEncore t I) k D M X fixed) := by
  obtain ⟨q,he,ok⟩ := valid_gates acct ar norm hi line
  have wind (j : J) := (formal_wind (q.loopData j) (.inr norm) (ok j).1.ready (ok j).2).1
  exact ⟨q,he,fun j => ⟨(ok j).1,(ok j).2,wind j⟩,
    estimate_of_circle acct line he (fun j => (ok j).1) wind⟩

end AbsoluteHodge.Bridge.K1

