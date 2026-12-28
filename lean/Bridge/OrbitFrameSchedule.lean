module
public import Bridge.OrbitFramePanel
public import Bridge.SeedSchedule

/-! Reindexing and application to the measured home row in the actual
fine-packet schedule. No height or proximity hypotheses on the picks. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate OrbitMinor
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet
attribute [local instance] binary

variable {n : Type} [Fintype n] {q : ℕ} {B : ℕ → Matrix (Fin q) n ℤ}
    {G : Filtration n} {π : Proj n q} {L : Lift n q}

theorem Normal.reindex {k : ℕ → ℝ} (h : Normal k B G π L) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Normal (k ∘ ψ) (B ∘ ψ) G π L := by
  obtain ⟨u,hu,C,hC⟩ := h.charts
  exact ⟨h.grows.comp hψ.tendsto_atTop,
    fun i a ε he => hψ.tendsto_atTop.eventually (h.small i a ε he),
    ⟨fun j => u (ψ j),hu.comp hψ.tendsto_atTop,C,fun j => hC (ψ j)⟩,
    h.surj,h.real,h.section_eq,h.adapted,fun j => h.unit (ψ j),
    fun i a ε he => hψ.tendsto_atTop.eventually (h.coord_small i a ε he),
    fun i a ε he => hψ.tendsto_atTop.eventually (h.inv_small i a ε he),
    fun i a ε he => hψ.tendsto_atTop.eventually (h.right_small i a ε he)⟩

variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α ε : ℝ}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {φ : ℕ → ℕ}
    {b : ℕ → MarkedOrbitBranch W (Option (Fin q))}
    [DecidableEq n] [NeZero q] {e : n → ℤ} {A : Pairing n}
    {X : Screen W n} {H : ℕ → Region} [S.Brief H] {l r : ℝ}

theorem Normal.lower_home [Arena.Facts]
    (h : Normal K.height B G π L) (hu : (S.U : Filter ℕ) ≤ atTop)
    (hg : A.Pure G) (t : Tint S K N) (hn : 1 ≤ N) (ha : A.L ≤ N)
    (hbox : S.Box H l r) (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r)
    (hx : X.Fits N) (hw : X.wt = 0) (hF : X.F W.zero = active e) (hG : X.G W.zero = G)
    (mf : Moves X.F) (mg : Moves X.G)
    (trail : Trail c k γ α) (hφ : StrictMono φ) (he : K.height = k.k ∘ φ)
    (rows : ∀ j, GoodRows (pullbackRepHom (c (φ j)).pass X.ρ) e (B j))
    (P : ∀ j, Pivot (orbit (pullbackRepHom (c (φ j)).pass X.ρ) e) q)
    (pack : ∀ j, RowPackets (fine_slip (c (φ j)).toPair) g (P j).induced
      (P j).pick ε α (K.height j) (b j))
    (p : ∀ j, Pick (b j).leaf none) :
    2 * q * r + 2 * t.L.ηs * ((q:ℝ)-1) ≤
      t.C.size (t.C.back (fun j => copP (H j) (P j).Tᵀ) (t.reading (X.score S b p) H)) := by
  refine h.lower_screen hu hg (fun j => (rows j).first) t hn ha hbox hl hr hx hw hF hG
    mf mg p (trail_accurate trail hu hφ he ?_) (fun j => (P j).T) ?_
  · exact Eventually.of_forall fun j => (pack j).lands none (p j)
  intro j
  obtain ⟨a,hj,_⟩ := (pack j).origin (p j)
  rw [hj]
  exact (rows j).home (P j) a

end AbsoluteHodge.Bridge.OrbitFrame
