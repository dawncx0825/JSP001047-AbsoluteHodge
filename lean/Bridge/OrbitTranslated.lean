module
public import Bridge.SeedMeter
public import Bridge.OrbitScalarPacket

/-! Upper estimate for the entire quotient by simultaneous comparison
of its rows on short intervals, with independent embeddings per label. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate OrbitMinor
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet
attribute [local instance] binary

variable [Arena.Facts] {W : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {e : n → ℤ} {G : Filtration n} {A : Pairing n} {X : Screen W n}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H] {l r : ℝ}
    {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α ε : ℝ}
    {φ : ℕ → ℕ} {q : ℕ} {b : ℕ → MarkedOrbitBranch W (Option (Fin q))}
    (a : DigitCuts S H (fun j => depth ε (K.height j)))
    (P : ∀ j, Pivot (orbit (pullbackRepHom (c (φ j)).pass X.ρ) e) q)
    (pack : ∀ j, RowPackets (fine_slip (c (φ j)).toPair) g (P j).induced
      (P j).pick ε α (K.height j) (b j))

include pack in
theorem translated_row (i : Fin q) (p : ∀ j, Pick (b j).leaf (some i)) (t : Tint S K N) :
    ∑ d, slotTest a (fun j => (P j).T) (d,i) (t.table (fun _ : Unit => X.score S b p)) ≤
      t.C.size (bandPush t.C H (fun _ => oneRow (fun j => (e j : ℤ_[2])))
        (t.obj H (X.score S b p).pack)) := by
  choose x hj hm using fun j => (pack j).jumps i (p j)
  rw [a.total (I := Unit)]
  refine Finset.sum_le_sum fun d _ => t.C.size_strictMono.monotone ?_
  exact slot_pane t.C H (a.L d) P i x (X.score S b p).g
    (fun j => congrArg X.ρ (hj j)) _ (a.small d) hm (t.obj H (X.score S b p).pack)

include pack in
theorem upper_home (hu : (S.U : Filter ℕ) ≤ atTop)
    (hg : A.Pure G) (h1 : ∀ x ∈ G 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0)
    (hn : 1 ≤ N) (ha : A.L ≤ N)
    (hbox : S.Box H l r) (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r)
    (hx : X.Fits N) (hw : X.wt = 0) (hF : X.F W.zero = active e) (hG : X.G W.zero = G)
    (mf : Moves X.F) (mg : Moves X.G)
    (trail : Trail c k γ α) (hφ : StrictMono φ) (he : K.height = k.k ∘ φ)
    {η : ℝ → ℝ} {lo hi : ℝ} (ans : Answer S K N (fun j => (b j).leaf))
    (ok : WeakTestAgreement False η lo hi (slotTest a (fun j => (P j).T)) ans
      (fun i _ => X.score S b (ans.pick i))) :
    (ans.tint none).C.size (bandPush (ans.tint none).C H (fun j => (P j).T)
      ((ans.tint none).reading (X.score S b (ans.pick none)) H)) ≤ 2 * q * r := by
  refine (slotTest_total a (fun j => (P j).T)
    ((ans.tint none).table (fun _ : Unit => X.score S b (ans.pick none)))).trans ?_
  have hs : ∑ _i : Fin q, (2*r) = 2*q*r := by simp; ring
  rw [← hs]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ok.agree (d,i) none (some i))) ?_
  exact (translated_row a P pack i (ans.pick (some i)) (ans.tint (some i))).trans
    (scalar_packet hu hg h1 _ hn ha hbox hl hr hx hw hF hG mf mg trail hφ he pack _)

end AbsoluteHodge.Bridge.OrbitFrame
