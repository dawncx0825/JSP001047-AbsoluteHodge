module
public import Bridge.ScreenPPQuiet

/-! For a diagonal score, a compatible frame display and the sector code give
a constant specializing disk. The resulting table is the actual tint table. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena MarkedSystems Puiseux Matrix

variable [Digit] [FullBand.Core] {V : Chapel} {Z : Type}
    {a : ℕ → Hour V Z} {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}

structure Display (a : ℕ → Hour V Z) (k : LogScale S.U) (N : ℕ) where
  tint : Tint S k N
  packet : ℕ → Z
  pick (i : ℕ) : (a i).Choice (packet i)
  marks (i : ℕ) : Motifs V (tint.arena i)
  score (j : V.J) : Score S (V.RankI j)

namespace Display

def view (w : Display a k N) : EvaluationWindow a where
  arch := w.tint.arena
  packet := w.packet
  pick := w.pick
  motifs := w.marks

variable (w : Display a k N) (j : V.J) (r : ℕ → Region) [S.Brief r]

def Marked (y : ∀ _ : ℕ, (V.f j).P.Y) : Prop :=
  Raw.Shows (B := w.tint.B) (fun i => w.marks i j (r i) (y i)) (w.tint.obj r (w.score j).pack).val

lemma marked_of_align (y : ℕ → (V.f j).P.Y) (eq : (w.score j).F = (w.score j).G)
    {d e : V.RankI j → ℤ} (A : ℕ → Matrix (V.RankI j) (V.RankI j) ℂ)
    (fits : FlagInterpolation.Fits N (w.score j).F)
    (hs : FlagInterpolation.Shows (w.score j).F d (matrixGerm S.U A))
    (ht : FlagInterpolation.Shows (w.score j).F e ((matrixGerm S.U A).map (germMap S.U (starRingEnd ℂ))))
    (hp : FlagInterpolation.ControlledFrame k (w.score j).wt (matrixGerm S.U A))
    (cp : ComplexBandFamily w.tint.B Therm.front (V.RankI j))
    (shown : cp.Shows (FlagInterpolation.tableau w.tint.W d e A))
    (marks : ∀ᶠ i in S.U, (cp i).restrict ((r i).all _) = w.marks i j (r i) (y i)) :
    w.Marked j r y := by
  have same : (w.score j).pack = FlagInterpolation.Pack.one (w.score j).wt (w.score j).F := by
    unfold Score.pack
    rw [← eq]
    unfold FlagInterpolation.Pack.two FlagInterpolation.Pack.one
    congr 1
    funext z
    fin_cases z <;> rfl
  change Raw.Shows _ (w.tint.L.obj r (w.score j).pack)
  rw [same, FlagInterpolation.Lamp.obj,w.tint.lights.align A fits hs ht hp]
  exact (shown.restrict (fun i => (r i).all _)).congr_eventually marks

variable {Γ : Type 2} (F : Γ → Display a k N) (β : Γ → ℕ → ℝ) (C : ℝ)

abbrev stage := lineup (fun g => (F g).view) β k C

def landing {g : Γ} (τ : (stage F β C).Turn g) (i : ℕ) : (V.f j).P.Y :=
  (a i).perch ((F g).pick i) j (τ.s i) (q (sectorW (C * k.height i) (τ.θ i)))

def Encoded (x : ∀ i, (a i).SectorChart j (r i).len) : Prop :=
  ∀ g (τ : (stage F β C).Turn g),
    (F g).Marked j r (landing j F β C τ) ∧
    ∀ᶠ i in S.U, (x i).code ((F g).pick i) (τ.s i) (sectorW (C * k.height i) (τ.θ i))
      (landing j F β C τ i) =
      GeneralLinearGroup.map (PadicInt.toZModPow (r i).len) (((F g).score j).g i)

lemma from_code {x : ∀ i, (a i).SectorChart j (r i).len} (u : Encoded j r F β C x) :
    (stage F β C).Post (fun g => (F g).tint.reading ((F g).score j) r) := by
  refine .base (Lineup.after_of_constant (.base (.seed x ?_)))
  rintro ⟨g,τ⟩
  obtain ⟨showing,eq⟩ := u g τ
  apply (Raw.Shows.run showing (fun i => relay (r i) (((F g).score j).g i))).congr_eventually
  filter_upwards [eq] with i hi
  let w := F g
  let y := landing j F β C τ i
  let z := sectorW (C * k.height i) (τ.θ i)
  change run (relay (r i) ((w.score j).g i)).toEquiv (w.marks i j (r i) y) =
    (w.tint.arena i).shift ((a i).noteAt Therm.front (w.marks i) (w.pick i) (τ.s i) z j (r i) (x i) y)
      Therm.front.l
  rw [Hour.noteAt,Arena.shift_shift,neg_add_cancel,Arena.shift_zero]
  change (x i).code (w.pick i) (τ.s i) z y = _ at hi
  rw [hi]
  rfl

def Complete : Prop :=
  ∀ j (r : ℕ → Region) [S.Brief r] {l h : ℝ}, S.Box r l h → ∃ x, Encoded j r F β C x

@[implicit_reducible] def reading (all : Complete F β C) :
    Reading (stage F β C) V.RankI where
  read j r _ g := (F g).tint.reading ((F g).score j) r
  post j r _ _ _ box := (all j r box).elim (fun _ e => from_code j r F β C e)

theorem table_eq (all : Complete F β C) (g : Γ) :
    (reading F β C all).table g = (F g).tint.table (F g).score := rfl

end Display
end AbsoluteHodge.Bridge.PP
