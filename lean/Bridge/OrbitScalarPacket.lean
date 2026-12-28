module
public import Bridge.OrbitScalar

/-! Scalar estimate for any selected embedding in any packet on the
fine branch. No quotient or home packet is used. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.MarkedSystems PeriodBounds.FlagInterpolation
open PeriodBounds.SchwarzBounds PeriodBounds.LimitStates PeriodBounds.DigitWindows
open PeriodBounds.HodgeBounds PeriodBounds.ArithmeticOrbits PeriodBounds.ReturnBounds
open scoped Alphabet
attribute [local instance] binary

variable [Arena.Facts] {W : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {e : n → ℤ} {G : Filtration n} {A : Pairing n} {X : Screen W n}
    {S : Scale ℕ} {K : LogScale S.U} {N : ℕ} {H : ℕ → Region} [S.Brief H] {l r : ℝ}

theorem scalar_score {I : Type} {b : ℕ → MarkedOrbitBranch W I} {i : I}
    (hg : A.Pure G) (h1 : ∀ x ∈ G 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0)
    (t : Tint S K N) (hn : 1 ≤ N) (ha : A.L ≤ N)
    (hbox : S.Box H l r) (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r)
    (hx : X.Fits N) (hw : X.wt = 0) (hF : X.F W.zero = active e) (hG : X.G W.zero = G)
    (mf : Moves X.F) (mg : Moves X.G)
    (p : ∀ j, Pick (b j).leaf i) (hz : Accurate K (fun j => (b j).plays (p j))) :
    t.C.size (bandPush t.C H (fun _ => oneRow (fun a => (e a : ℤ_[2])))
      (t.obj H (X.score S b p).pack)) ≤ 2 * r := by
  obtain ⟨D,hD⟩ := exists_gt (max t.c 0)
  have hw' : (base S.U e G).wt = (X.score S b p).pack.wt := hw.symm
  rw [← nearby_obj t (base_valid S.U e hg hn ha) (hz.score_valid hx) hw'
    ((le_max_left ..).trans_lt hD) (hz.score_nearby hF hG mf mg t.ξ ((le_max_right ..).trans_lt hD))]
  exact scalar_base hg h1 t hn ha hbox hl hr

variable {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α ε : ℝ}
    {φ : ℕ → ℕ} {q : ℕ} {b : ℕ → MarkedOrbitBranch W (Option (Fin q))}

theorem scalar_packet (hu : (S.U : Filter ℕ) ≤ atTop)
    (hg : A.Pure G) (h1 : ∀ x ∈ G 1, (fun a => (e a : ℂ)) ⬝ᵥ x = 0)
    (t : Tint S K N) (hn : 1 ≤ N) (ha : A.L ≤ N)
    (hbox : S.Box H l r) (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r)
    (hx : X.Fits N) (hw : X.wt = 0) (hF : X.F W.zero = active e) (hG : X.G W.zero = G)
    (mf : Moves X.F) (mg : Moves X.G)
    (trail : Trail c k γ α) (hφ : StrictMono φ) (he : K.height = k.k ∘ φ)
    {ρ : ∀ j, (c (φ j)).Z.Anchor →* GL (Fin q) ℤ_[2]}
    {a : ∀ j, Fin q → (c (φ j)).Z.Anchor}
    (pack : ∀ j, RowPackets (fine_slip (c (φ j)).toPair) g (ρ j)
      (a j) ε α (K.height j) (b j))
    {i : Option (Fin q)} (p : ∀ j, Pick (b j).leaf i) :
    t.C.size (bandPush t.C H (fun _ => oneRow (fun x => (e x : ℤ_[2])))
      (t.obj H (X.score S b p).pack)) ≤ 2 * r :=
  scalar_score hg h1 t hn ha hbox hl hr hx hw hF hG mf mg p
    (trail_accurate trail hu hφ he (Eventually.of_forall fun j => (pack j).lands i (p j)))

end AbsoluteHodge.Bridge.OrbitFrame
