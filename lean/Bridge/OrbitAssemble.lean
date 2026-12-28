module
public import Bridge.OrbitFrameSchedule

/-! A single positive comparison at the prescribed branch sequence.
The comparison is specialized only after the cutoff neighborhood and
height have been taken into account. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate OrbitMinor
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
attribute [local instance] binary

def ImpossiblePackets [Arena.Facts] : Prop :=
  ∀ {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α ε : ℝ}
    {n : Type} [Fintype n] [DecidableEq n] {q : ℕ} [NeZero q]
    {B : ℕ → Matrix (Fin q) n ℤ} {G : Filtration n} {π : Proj n q} {L : Lift n q}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {φ : ℕ → ℕ}
    {b : ℕ → MarkedOrbitBranch W (Option (Fin q))}
    {e : n → ℤ} {A : Pairing n} {X : Screen W n}
    {η : ℝ → ℝ} {lo hi : ℝ} {U : Set W.Mark} {r : ℝ},
    Normal K.height B G π L → (S.U : Filter ℕ) ≤ atTop →
    A.Pure G → (∀ x ∈ G 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0) →
    1 ≤ N → A.L ≤ N → X.Fits N → X.wt = 0 → X.F W.zero = active e → X.G W.zero = G →
    Moves X.F → Moves X.G → Trail c k γ α → StrictMono φ → K.height = k.k ∘ φ →
    (∀ j, GoodRows (pullbackRepHom (c (φ j)).pass X.ρ) e (B j)) →
    ∀ (P : ∀ j, Pivot (orbit (pullbackRepHom (c (φ j)).pass X.ρ) e) q),
    (∀ j, RowPackets (fine_slip (c (φ j)).toPair) g (P j).induced
      (P j).pick ε α (K.height j) (b j)) →
    1 < q → 0 < ε → 0 < η hi →
    Scheduled S.U g (α + ε * (q:ℝ)^2) U r S K b →
    (∀ {D : Type} [Finite D] (f : D → Table S (fun _ : Unit => n) → ℝ),
      (∀ d, Measurement (f d)) →
      ∃ a : Answer S K N (fun j => (b j).leaf),
        WeakTestAgreement False η lo hi f a (fun p _ => X.score S b (a.pick p))) → False

end AbsoluteHodge.Bridge.OrbitFrame
