module
public import Bridge.MotionTarget
public import Bridge.OrbitTranslated
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Packets.Construction
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Separation
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TransportProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs

/-! The coarse comparison only uses two labels. For the moving flag, compare
one sum of row readings on the home label with the sum on their respective
labels. No common profile, common exponent or componentwise agreement is
assumed here. The allowable error is strictly less than the rank loss.
Adapted from Bridge.SeedDual, SeedBad, OrbitArithmetic, OrbitTranslated,
OrbitAssembleRows and OrbitConflict. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.RankTest
open Matrix Filter Isolate OrbitMinor Module OrbitFrame
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet Topology
attribute [local instance] binary
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000
theorem pair_bound : TwoSidedOrbitBound := by
  let := CyclicCoordinates.Claims.holds
  let := FullBand.Nesting.holds
  let d := Dispatch.of_prerequisites
  intro _ _ _ _ _ T
  exact TwoSidedOrbitBound.of_prerequisites d (PacketSupply.of_prerequisites d)
    (Roped.of_prerequisites d) InsertionMatch.ThinDyadicGapBound.of_prerequisites T

variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {I : Type} [Fintype I] [DecidableEq I]

theorem pair_cert (ho : TwoSidedOrbitBound) [Arena.Facts]
    (Y : Screen W I) (hY : TwoSidedComparisonData Y)
    (ρ : W.Anchor →* GL I ℤ_[2]) (ht : UnitTwist Y.ρ ρ) (h : Trail c k γ α) :
    MatrixCert atTop k.k (fun n => dualGroup (fieldRep (pullbackRepHom (c n).pass ρ)).range) := by
  have hc : MatrixCert atTop k.k (fun n => dualGroup (arithmetic ρ (c n).pass)) :=
    (ho Y hY (fun i => coarse_slip (c i).toPair) k.k (slow_coarse h)).linked _ (fun _ => dual_integral (integral_arithmetic _ _))
      (dual_twist_link ht (fun n => (c n).Z) (fun n => (c n).pass))
  simpa only [arithmetic_eq,reachHom,fieldRep] using hc

local notation "F" => ℚ_[2]
theorem pair_frames (ho : TwoSidedOrbitBound) [Arena.Facts]
    (Y : Screen W (Option I)) (hY : TwoSidedComparisonData Y)
    (ρ : W.Anchor →* GL (Option I) ℤ_[2]) (ht : UnitTwist Y.ρ ρ)
    (h : Trail c k γ α) (v : I → ℤ)
    (hu : ∀ a, (rationalAction ρ a).val *ᵥ Pi.single none 1 = Pi.single none 1)
    (bad : ¬ ∀ᶠ i in atTop, ∀ a ∈ arithmetic ρ (c i).pass,
      coords F v ᵥ* a.val = coords F v) :
    ∃ (q : ℕ) (_ : NeZero q) (φ : ℕ → ℕ) (B : ℕ → Matrix (Fin q) (Option I) ℤ),
      1 < q ∧ q ≤ Fintype.card (Option I) ∧ StrictMono φ ∧
      SubpowerNormMatrix atTop (k.k ∘ φ) B ∧
      ∀ i, GoodRows (pullbackRepHom (c (φ i)).pass ρ) (mark v) (B i) ∧
        finrank F (fieldSpan (orbit (pullbackRepHom (c (φ i)).pass ρ) (mark v))) = q := by
  let τ := fun i => pullbackRepHom (c i).pass ρ
  let D := fun i => fieldSpan (orbit (τ i) (mark v))
  have hf : ∃ᶠ i in atTop, 1 < finrank F (D i) := by
    intro h'
    exact bad (h'.mono fun i hi => fixed_rank_one _ v hu (not_lt.mp hi))
  have bd (i) : finrank F (D i) ≤ Fintype.card (Option I) := by
    simpa using (D i).finrank_le
  obtain ⟨q,φ,hq,hb,hφ,hr⟩ := fixed_subsequence _ bd hf
  have : NeZero q := ⟨by omega⟩
  have he : mark v ≠ 0 := fun e => one_ne_zero (congrFun e none)
  obtain ⟨N,B,hs,hB⟩ := from_cert_tail τ he k.grows
    (pair_cert ho Y hY ρ ht h) hφ hr
  exact ⟨q,this,fun i => φ (N+i),B,hq,hb,fun _ _ hij => hφ (Nat.add_lt_add_left hij N),hs,
    fun i => ⟨hB i,hr _⟩⟩


section
variable [Arena.Facts] {n : Type} [Fintype n] [DecidableEq n]
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H]
    {q : ℕ} {b : ℕ → MarkedOrbitBranch W (Option (Fin q))}

/-- The base label contributes all rows. Each translated label contributes one row. -/
def loss (X : Screen W n) {m : ℕ → ℕ} (a : DigitCuts S H m)
    (T : ℕ → Matrix (Fin q) n ℤ_[2])
    (ans : Answer S K N (fun j => (b j).leaf)) : ℝ :=
  (∑ i, ∑ d, slotTest a T (d,i)
    ((ans.tint none).table (fun _ : Unit => X.score S b (ans.pick none)))) -
  (∑ i, ∑ d, slotTest a T (d,i)
    ((ans.tint (some i)).table (fun _ : Unit => X.score S b (ans.pick (some i)))))

def SlotAt (X : Screen W n) (N : ℕ) : Prop :=
  ∀ q : ℕ, 1 < q → ∀ {α lo hi : ℝ}, Window α lo hi →
    ∀ {τ : Type} [Fintype τ] (v : τ → W.A), Algebra.adjoin W.E (Set.range v) = ⊤ →
    ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
    ∃ U ∈ 𝓝 W.zero, ∃ r,
    ∀ {S : Scale ℕ} {K : LogScale S.U} {b : ℕ → MarkedOrbitBranch W (Option (Fin q))},
      Scheduled u v α U r S K b →
      ∀ {H : ℕ → Region} [S.Brief H] {l r' : ℝ}, S.Box H l r' →
      ∀ {m : ℕ → ℕ} (a : DigitCuts S H m) (T : ℕ → Matrix (Fin q) n ℤ_[2]),
      ∃ ans : Answer S K N (fun j => (b j).leaf),
        loss (b := b) X a T ans < 2 * (ans.tint none).L.ηs * ((q:ℝ)-1)

theorem of_positive {X : Screen W n} (h : PositiveAt X N) : SlotAt X N := by
  intro q hq α lo hi win τ _ v hv
  obtain ⟨u,hu,η,hη,full⟩ := h
  obtain ⟨U,hU,r,run⟩ := full (Option (Fin q)) win v hv
  refine ⟨u,hu,U,hU,r,?_⟩
  intro S K b sch H _ l r' box m a T
  obtain ⟨ans,ok⟩ := run sch (slotTest a T) (slotTest_measure a T box)
  refine ⟨ans,?_⟩
  have pos : 0 < (ans.tint none).L.ηs :=
    (hη hi ⟨((le_max_left ..).trans_lt win.lower).trans win.open_lt,win.upper⟩).trans_le
      (ok.approved none)
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  apply lt_of_le_of_lt _ (mul_pos (mul_pos two_pos pos) (sub_pos.mpr hq'))
  apply sub_nonpos.mpr
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun d _ => ok.agree (d,i) none (some i))

end
theorem exclude_scheduled [Arena.Facts] :
  ∀ {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α ε : ℝ}
    {n : Type} [Fintype n] [DecidableEq n] {q : ℕ} [NeZero q]
    {B : ℕ → Matrix (Fin q) n ℤ} {G : Filtration n} {π : Proj n q} {L : Lift n q}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {φ : ℕ → ℕ}
    {b : ℕ → MarkedOrbitBranch W (Option (Fin q))}
    {e : n → ℤ} {A : Pairing n} {X : Screen W n}
    {U : Set W.Mark} {r : ℝ},
    Normal K.height B G π L → (S.U : Filter ℕ) ≤ atTop →
    A.Pure G → (∀ x ∈ G 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0) →
    1 ≤ N → A.L ≤ N → X.Fits N → X.wt = 0 → X.F W.zero = active e → X.G W.zero = G →
    Moves X.F → Moves X.G → Trail c k γ α → StrictMono φ → K.height = k.k ∘ φ →
    (∀ j, GoodRows (pullbackRepHom (c (φ j)).pass X.ρ) e (B j)) →
    ∀ (P : ∀ j, Pivot (orbit (pullbackRepHom (c (φ j)).pass X.ρ) e) q),
    (∀ j, RowPackets (fine_slip (c (φ j)).toPair) g (P j).induced
      (P j).pick ε α (K.height j) (b j)) →
    1 < q → 0 < ε →
    Scheduled S.U g (α + ε * (q:ℝ)^2) U r S K b →

    (∀ {H : ℕ → Region} [S.Brief H] {l r' : ℝ}, S.Box H l r' →
      ∀ {m : ℕ → ℕ} (a : DigitCuts S H m) (T : ℕ → Matrix (Fin q) n ℤ_[2]),
      ∃ ans : Answer S K N (fun j => (b j).leaf),
        loss (b := b) X a T ans < 2 * (ans.tint none).L.ηs * ((q:ℝ)-1)) → False := by
  intro W σ ι _ _ g idx c k γ α ε n _ _ q _ B G π L S K N φ b e A X U r
    h' hu hg h1 hn ha hfit hw hF hG mf mg trail hφ hK rows P pack _ hε sch hans
  let R := |horizon N 0|
  have hr : horizon N 0 ≤ R := le_abs_self _
  have hl := neg_le_neg hr
  have tr := sch.scale.tr
  have box := tr.macro_box (show -R ≤ R from neg_le_self (abs_nonneg _))
  let H := Region.macro K (-R) R
  let : S.Brief H := box.narrow_word
  obtain ⟨a⟩ := digitCuts tr box hε
  let T := fun j => (P j).T
  obtain ⟨ans,ok⟩ := hans box a T
  have lower := h'.lower_home hu hg (ans.tint none) hn ha box hl hr hfit hw
    hF hG mf mg trail hφ hK
    rows P pack (ans.pick none)
  have high := lower.trans (slotTest_total a T
    ((ans.tint none).table (fun _ : Unit => X.score S b (ans.pick none))))
  have low : (∑ i, ∑ d, slotTest a T (d,i)
      ((ans.tint (some i)).table (fun _ : Unit => X.score S b (ans.pick (some i))))) ≤
      2 * q * R := by
    have hs : ∑ _i : Fin q, (2*R) = 2*q*R := by simp; ring
    rw [← hs]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (translated_row a P pack i (ans.pick (some i)) (ans.tint (some i))).trans
      (scalar_packet hu hg h1 _ hn ha box hl hr hfit hw hF hG
        mf mg trail hφ hK pack _)
  refine not_lt_of_ge ?_ ok
  rw [loss, le_sub_iff_add_le, add_comm]
  exact (add_le_add low (le_refl _)).trans high

variable [Arena.Facts] {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {n : Type} [Fintype n] [DecidableEq n] {e : n → ℤ}
    {G : Filtration n} {A : Pairing n} {X : Screen W n}
    {u : Ultrafilter ℕ} {η : ℝ → ℝ} {N : ℕ}

structure Data (X : Screen W n) (e : n → ℤ) (G : Filtration n) : Prop where
  cont : Continuous X.ρ
  wt : X.wt = 0
  active_eq : X.F W.zero = active e
  hodge_eq : X.G W.zero = G
  motionF : Moves X.F
  motionG : Moves X.G
  kills (x) : x ∈ G 1 → (fun a => (e a : ℂ)) ⬝ᵥ x = 0
  comparisons : ∃ᶠ N in atTop, X.Fits N ∧ SlotAt X N

theorem exclude_normal (labels : ResidueLabelExistence)
    (hg : A.Pure G) (hx : Data X e G) (trail : Trail c k γ α)
    {q : ℕ} [NeZero q] (hq : 1 < q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {B : ℕ → Matrix (Fin q) n ℤ} {π : Proj n q} {L : Lift n q}
    (h : Normal (k.k ∘ φ) B G π L)
    (rows : ∀ j, GoodRows (pullbackRepHom (c (φ j)).pass X.ρ) e (B j))
    (P : ∀ j, Pivot (orbit (pullbackRepHom (c (φ j)).pass X.ρ) e) q) : False := by
  obtain ⟨N,⟨hfit,hfull⟩,hn,ha⟩ := (hx.comparisons.and_eventually
    ((eventually_ge_atTop 1).and (eventually_ge_atTop A.L))).exists
  obtain ⟨ε,lo,hi,hε,hw⟩ := price_window q trail.α_mem
  obtain ⟨u,hu,U,hU,r,hans⟩ := hfull q hq hw g trail.gen
  have hc (j : ℕ) : Continuous (P j).induced :=
    (P j).continuous_induced (hx.cont.comp (continuous_pullAnchor _))
  obtain ⟨ψ,K,b,hψ,hK,sch,pack⟩ := trail_schedule labels trail u hu hU r hε hφ
    (fun j => (P j).induced) hc (fun j => (P j).pick)
  have h' : Normal K.height (B ∘ ψ) G π L := by
    rw [hK]
    exact h.reindex hψ
  exact exclude_scheduled (S := asScale K) (K := K) (b := b)
    h' hu hg hx.kills hn ha hfit hx.wt hx.active_eq hx.hodge_eq hx.motionF hx.motionG
    trail (hφ.comp hψ) hK (fun j => rows (ψ j)) (fun j => P (ψ j)) pack
    hq hε sch (hans sch)

theorem exclude_rank (labels : ResidueLabelExistence)
    (hg : A.Pure G) (hx : Data X e G) (trail : Trail c k γ α)
    {q : ℕ} [NeZero q] (hq : 1 < q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {B : ℕ → Matrix (Fin q) n ℤ} (hb : SubpowerNormMatrix atTop (k.k ∘ φ) B)
    (hrows : ∀ j, GoodRows (pullbackRepHom (c (φ j)).pass X.ρ) e (B j) ∧
      finrank ℚ_[2] (fieldSpan (orbit (pullbackRepHom (c (φ j)).pass X.ρ) e)) = q) : False := by
  obtain ⟨ψ,π,L,hψ,h⟩ := frames B (fun j => (hrows j).1.full)
    (k.grows.comp hφ.tendsto_atTop) hb hg
  exact exclude_normal labels hg hx trail hq (hφ.comp hψ) h
    (fun j => (hrows (ψ j)).1) (fun j => Classical.choice (OrbitMinor.pick (hrows (ψ j)).2))

end AbsoluteHodge.Bridge.RankTest
