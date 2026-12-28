module
public import Bridge.ScreenPPActive
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.GrowingPrefixes

/-! Common prefixes for countably many lists and the passage from framed
arithmetic comparison to the list matching used for measurements. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology

lemma common_prefix {ι D : Type} [Countable D] {f : Filter ι}
    {k : ι → ℕ} (hk : Tendsto k f atTop) {q : D → ι → ℕ}
    (hq : ∀ d, Tendsto (q d) f atTop) :
    ∃ p : ι → ℕ, Tendsto p f atTop ∧ ∀ d, ∀ᶠ i in f, p i ≤ q d i := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat D
  let P i n := ∀ d, e d < n → n ≤ q d i
  let p i := Nat.findGreatest (P i) (k i)
  have hp : Tendsto p f atTop := by
    refine tendsto_atTop.2 fun n => ?_
    have fin : Set.Finite {d | e d < n} := (Set.finite_Iio n).preimage he.injOn
    have small : ∀ᶠ i in f, P i n :=
      (eventually_all_finite fin).mpr fun d _ => (hq d).eventually (eventually_ge_atTop n)
    filter_upwards [hk.eventually (eventually_ge_atTop n),small] with i hi hs
    exact Nat.le_findGreatest hi hs
  refine ⟨p,hp,fun d => ?_⟩
  filter_upwards [hp.eventually (eventually_gt_atTop (e d))] with i hi
  have ps : P i (p i) :=
    Nat.findGreatest_spec (P := P i) (Nat.zero_le _) (by simp [P])
  exact ps d hi

variable [Digit] {V : Chapel} {Z ι : Type} {u : Ultrafilter ι} {k : LogScale u}
    {a : ι → Hour V Z} {t : Therm} {α : ℝ} {O : Type*} {seen : O → EvaluationWindow a → Prop}

lemma framed_of_edged (edged : Edged k t α seen) : Framed k t α seen := by
  intro D _ s hs
  obtain ⟨o,ho⟩ := edged s hs
  obtain ⟨p,hp,sm⟩ := common_prefix (tendsto_nat_floor_atTop.comp k.log.grows)
    (fun d => tendsto_tally k.grows (hs d))
  refine ⟨p,o,hp,?_⟩
  intro d v w hv hw
  exact Shelf.Agrees.mono (ho d hv hw) (sm d)

section
variable {S : Scale ℕ} {k : LogScale S.U} {a : ℕ → Hour V Z}
    {seen : O → EvaluationWindow a → Prop} {Γ : Type 2}

def lineup (v : Γ → EvaluationWindow a) (β : Γ → ℕ → ℝ) (k : LogScale S.U) (C : ℝ) :
    Lineup S k V.RankI (fun i => (a i).SectorChart) Γ where
  β := β
  arena g := (v g).arch
  song g := (v g).sings Therm.front k.height C
  t := Therm.front
  win := Therm.front_lt

lemma matched_of_framed (f : Framed k Therm.front α seen)
    (v : Γ → EvaluationWindow a) (β : Γ → ℕ → ℝ) (C : ℝ) :
    Matched (lineup v β k C) (fun o g => seen o (v g)) C α := by
  intro D _ s hc hv
  obtain ⟨p,o,hp,ho⟩ := f s hv
  refine ⟨p,o,hp,?_⟩
  intro g g' hg hg' d
  have r := ho d hg hg'
  unfold EvaluationWindow.Match at r
  rw [hc d] at r
  exact r

end
end AbsoluteHodge.Bridge.PP
