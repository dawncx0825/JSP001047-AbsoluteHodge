module
public import Bridge.HodgeMeasure
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs

/-! The two-label scheduled comparison with the diagonal profile
implies Fine on every return trail, for the original class. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter Isolate OrbitFrame Disk
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet Topology
attribute [local instance] binary arena_laws
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
local notation "Z₂" => ℤ_[2]
local notation "Key" => InsertionMatch.Key
variable {I : Type} [Fintype I] [DecidableEq I] {W : Hall}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H]

attribute [local instance] FullBand.Nesting.holds
variable {X : Panel 2 W I} {p : ℤ} {w : I → ℤ}
    {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A} {idx : σ → ι}
    {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    (int : (rowPanel X p).toArithmeticSystem.Integral)
local notation "R" => PanelScreen.screen int 0

/-- Only two packet labels, one symmetric band and two real numbers.
The profile is needed only at the translated label. -/
def PairAt (V : Screen W (Option I)) (N : ℕ) (w : I → ℤ) : Prop :=
  ∀ {a lo hi : ℝ}, Window a lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → W.A), Algebra.adjoin W.E (Set.range v) = ⊤ →
    ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧ ∃ U ∈ 𝓝 W.zero, ∃ r,
      ∀ {S : Scale ℕ} {K : LogScale S.U} {b : ℕ → MarkedOrbitBranch W (Option (Fin 1))},
        Scheduled u v a U r S K b →
        ∀ {s : ℕ → ℕ} [S.Brief (middle s)] {d : ℝ}, 0 < d → S.Box (middle s) (-d) d →
        ∃ A : Answer S K N (fun j => (b j).leaf),
          Standard ((A.tint (some 0)).L.state (V.score S b (A.pick (some 0))).diag) ∧
          ∀ z, scalarTest S (middle s) w z
              ((A.tint none).table (fun _ : Unit => V.score S b (A.pick none))) =
            scalarTest S (middle s) w z
              ((A.tint (some 0)).table (fun _ : Unit => V.score S b (A.pick (some 0))))

theorem pair_of_full {V : Screen W (Option I)} {u : Ultrafilter ℕ} {η : ℝ → ℝ}
    (hu : (u : Filter ℕ) ≤ atTop) (h : FullAt u True η (fun _ : Unit => V) N) :
    PairAt V N w := by
  intro a lo hi win τ _ v hv
  obtain ⟨U,hU,r,replies⟩ := h (Option (Fin 1)) win v hv
  refine ⟨u,hu,U,hU,r,?_⟩
  intro S K b sch s _ d _ box
  obtain ⟨ans,ok⟩ := replies sch (scalarTest S (middle s) w) (scalarTest_ok box w)
  exact ⟨ans,ok.profile trivial (some 0) (),fun z => ok.agree z none (some 0)⟩

theorem fine_of_pair (sound : (rowPanel X p).Sound)
    (hw : (fun j => (w j : ℂ)) ∈ (X.fiber W.zero).F p)
    (h : ∃ᶠ n in atTop, PairAt R n w) (tr : Trail c k γ α) :
    Fine (fun j => Gamma (rowSystem X.toArithmeticSystem p) (c j).pass) k w := by
  obtain ⟨N,cmp,fit⟩ := (h.and_eventually (PanelScreen.screen_fits int 0 sound)).exists
  obtain ⟨ε,lo,hi,he,win⟩ := price_window (Fintype.card (Option I)) tr.α_mem
  obtain ⟨u,hu,U,hU,r,run⟩ := cmp win g tr.gen
  refine ⟨ε/6,cutDepth ε ∘ k.k,by positivity,cut_price k he,?_⟩
  intro M a ha
  let φ := fun n => M+n
  have strict : StrictMono φ := fun _ _ lt => Nat.add_lt_add_left lt M
  let ρ := fun j => pullbackRepHom (c (φ j)).pass int.onAnchorZ
  have cont (j) : Continuous (ρ j) := int.continuous_onAnchorZ.comp (continuous_pullAnchor _)
  have lift (j) : ∃ t, contragredient _ (GeneralLinearGroup.map
      (algebraMap Z₂ ℚ_[2]) (ρ j t)) = a j := by
    have ha' : a j ∈ dualGroup (arithmetic int.onAnchorZ (c (φ j)).pass) := by
      rw [arithmetic_onAnchorZ]
      exact ha j
    obtain ⟨G,hG,rfl'⟩ := ha'
    obtain ⟨x,rfl⟩ := (mem_arithmetic _ _).mp hG
    exact ⟨x,rfl'⟩
  choose t ht using lift
  obtain ⟨ψ,J,b,hψ,eq,sch,pack⟩ :=
    paired_schedule residue_labels tr u hu hU r he strict ρ cont (fun j _ => t j)
  let S := asScale J
  let s := cutDepth ε ∘ J.height
  have digit : S.AtDigit (fun j => s j) (ε/3) := cut_digit sch.scale.tr he
  obtain ⟨box,left,_⟩ := three_boxes digit
  let _ : S.Brief (middle s) := box.narrow_word
  let _ : S.Brief (firstHalf s) := left.narrow_word
  obtain ⟨ans,st,agree⟩ := run sch (by positivity : 0 < ε/3) box
  have res := read_packet (b := b) int sound fit hw digit (by positivity)
    (depth_room sch.scale.tr he) (fun j => ρ (ψ j) (t (ψ j))) ans
    (fun i => trail_accurate tr hu (strict.comp hψ) eq
      (.of_forall fun j => (pack j).lands i (ans.pick i j)))
  have good : TwoArrows (coords ℚ_[2] w)
      (fun j => contragredient _ (GeneralLinearGroup.map (algebraMap Z₂ ℚ_[2])
        (ρ (ψ j) (t (ψ j))))) s := by
    apply res _ _ st agree
    · intro j
      obtain ⟨x,ex,hx⟩ := (pack j).origin (ans.pick none j)
      rw [ex]; exact hx
    · intro j
      obtain ⟨x,ex,hx⟩ := (pack j).jumps 0 (ans.pick (some 0) j)
      rw [ex]; exact hx
  simp only [ht] at good
  unfold s at good
  rw [eq] at good
  exact ⟨ψ,hψ,good⟩

#print axioms fine_of_pair
end AbsoluteHodge.Bridge.RankTest
