module
public import Bridge.OrbitAssemble
public import Bridge.SeedBad

/-! Turn a bad fixed-rank orbit sequence into a scheduled comparison.
The determinant chart is chosen first, and the cutoff for FullAt before
the final packet subsequence. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate OrbitMinor Module
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
attribute [local instance] binary

variable [Arena.Facts] {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {n : Type} [Fintype n] [DecidableEq n] {e : n → ℤ}
    {G : Filtration n} {A : Pairing n} {X : Screen W n}
    {u : Ultrafilter ℕ} {η : ℝ → ℝ} {N : ℕ}

/-- The comparison on the untwisted marked screen must give a positive
floor in the interior of the admissible window. -/
def PositiveAt (X : Screen W n) (N : ℕ) : Prop :=
  ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
    ∃ η : ℝ → ℝ, (∀ hi ∈ Set.Ioo (7/10:ℝ) 1, 0 < η hi) ∧
      FullAt u False η (fun _ : Unit => X) N

structure MarkedData (X : Screen W n) (e : n → ℤ) (G : Filtration n) : Prop where
  cont : Continuous X.ρ
  wt : X.wt = 0
  active_eq : X.F W.zero = active e
  hodge_eq : X.G W.zero = G
  motionF : Moves X.F
  motionG : Moves X.G
  kills (x) : x ∈ G 1 → (fun a => (e a : ℂ)) ⬝ᵥ x = 0
  comparisons : ∃ᶠ N in atTop, X.Fits N ∧ PositiveAt X N

theorem exclude_normal (imp : ImpossiblePackets) (labels : ResidueLabelExistence)
    (hg : A.Pure G) (hx : MarkedData X e G) (trail : Trail c k γ α)
    {q : ℕ} [NeZero q] (hq : 1 < q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {B : ℕ → Matrix (Fin q) n ℤ} {π : Proj n q} {L : Lift n q}
    (h : Normal (k.k ∘ φ) B G π L)
    (rows : ∀ j, GoodRows (pullbackRepHom (c (φ j)).pass X.ρ) e (B j))
    (P : ∀ j, Pivot (orbit (pullbackRepHom (c (φ j)).pass X.ρ) e) q) : False := by
  obtain ⟨N,⟨hfit,u,hu,η,hη,hfull⟩,hn,ha⟩ := (hx.comparisons.and_eventually
    ((eventually_ge_atTop 1).and (eventually_ge_atTop A.L))).exists
  obtain ⟨ε,lo,hi,hε,hw⟩ := price_window q trail.α_mem
  have hpos : 0 < η hi := hη hi
    ⟨((le_max_left ..).trans_lt hw.lower).trans hw.open_lt,hw.upper⟩
  obtain ⟨U,hU,r,hans⟩ := hfull (Option (Fin q)) hw g trail.gen
  have hc (j : ℕ) : Continuous (P j).induced :=
    (P j).continuous_induced (hx.cont.comp (continuous_pullAnchor _))
  obtain ⟨ψ,K,b,hψ,hK,sch,pack⟩ := trail_schedule labels trail u hu hU r hε hφ
    (fun j => (P j).induced) hc (fun j => (P j).pick)
  have h' : Normal K.height (B ∘ ψ) G π L := by
    rw [hK]
    exact h.reindex hψ
  exact imp (S := asScale K) (K := K) (b := b) (lo := lo) (hi := hi) (η := η)
    h' hu hg hx.kills hn ha hfit hx.wt hx.active_eq hx.hodge_eq hx.motionF hx.motionG
    trail (hφ.comp hψ) hK (fun j => rows (ψ j)) (fun j => P (ψ j)) pack
    hq hε hpos sch (hans sch)

theorem exclude_rank (imp : ImpossiblePackets) (labels : ResidueLabelExistence)
    (hg : A.Pure G) (hx : MarkedData X e G) (trail : Trail c k γ α)
    {q : ℕ} [NeZero q] (hq : 1 < q) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {B : ℕ → Matrix (Fin q) n ℤ} (hb : SubpowerNormMatrix atTop (k.k ∘ φ) B)
    (hrows : ∀ j, GoodRows (pullbackRepHom (c (φ j)).pass X.ρ) e (B j) ∧
      finrank ℚ_[2] (fieldSpan (orbit (pullbackRepHom (c (φ j)).pass X.ρ) e)) = q) : False := by
  obtain ⟨ψ,π,L,hψ,h⟩ := frames B (fun j => (hrows j).1.full)
    (k.grows.comp hφ.tendsto_atTop) hb hg
  exact exclude_normal imp labels hg hx trail hq (hφ.comp hψ) h
    (fun j => (hrows (ψ j)).1) (fun j => Classical.choice (OrbitMinor.pick (hrows (ψ j)).2))

end AbsoluteHodge.Bridge.OrbitFrame
