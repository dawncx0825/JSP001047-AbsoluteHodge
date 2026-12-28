module
public import Bridge.ScreenPPCode
public import Bridge.ScreenPPGrid

/-! Allow arbitrary marks in a common sector, with covariance under changes
of marking. The two sampling radii eventually lie inside the uniform stage. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena MarkedSystems Puiseux Matrix

variable [Digit] [FullBand.Core] {V : Chapel} {Z : Type}
    {a : ℕ → Hour V Z} {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}

def Equivariant {A : Arena} (M : Motifs V A) (j : V.J) (r : Region) : Prop :=
  ∀ y y' (e : (V.f j).P.co y = (V.f j).P.co y'),
    M j r y' = run (DigitWindows.ccontra (Word r) ((V.f j).turn r.len y y' e)) (M j r y)

omit [FullBand.Core] in
lemma independent {A : Arena} {M : Motifs V A} {j : V.J} {r : Region} (hm : Equivariant M j r)
    {d : Hour V Z} {m : Stage V} (ha : d.AdmissibleStage m)
    {z : Z} (p : d.Choice z) (b : d.SectorChart j r.len) {s w : ℂ}
    (hu : (s,w) ∈ pod m.size m.r) {y} (hy : d.At p j s (q w) y) :
    d.notesAt Therm.front M p s w j r b = d.noteAt Therm.front M p s w j r b y := by
  have hy' := ha.at_perch p j s w hu.1 hu.2
  have e := (show (V.f j).P.co y = _ from hy).trans
    (show (V.f j).P.co (d.perch p j s (q w)) = _ from hy').symm
  exact d.noteAt_change _ _ _ _ _ _ _ _ _ _ _ (code_change b ha hu hy e) (hm _ _ e)

namespace Display

variable (j : V.J) (r : ℕ → Region) [S.Brief r]
    {Γ : Type 2} (F : Γ → Display a k N) (β : Γ → ℕ → ℝ) (C : ℝ)

lemma eventually_pod (tr : S.Trace k) (hc : 0 < C) {g : Γ}
    {lo : ℝ} (hl : 0 < lo) (hβ : ∀ i, lo ≤ β g i) (m : Stage V)
    (τ : (stage F β C).Turn g) :
    ∀ᶠ i in S.U, (τ.s i,sectorW (C * k.height i) (τ.θ i)) ∈ pod m.size m.r := by
  have grow := (tendsto_rpow_atTop hl).comp k.grows
  have grow' := k.grows.const_mul_atTop hc
  have small := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).eventually (gt_mem_nhds m.size_pos)
  have small' := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow').eventually (gt_mem_nhds m.good)
  filter_upwards [τ.circle,small,small'] with i hi h h'
  refine ⟨?_,?_⟩
  · simp only [hi,Lineup.radius]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg
      (Real.rpow_le_rpow_of_exponent_le (tr.one_lt i).le (hβ i)))) h
  · simpa only [norm_sectorW,Function.comp_apply] using h'

def Chosen (x : ∀ i, (a i).SectorChart j (r i).len) : Prop :=
  ∀ g (τ : (stage F β C).Turn g), ∃ y, (F g).Marked j r y ∧
    ∀ᶠ i in S.U,
      let w := sectorW (C * k.height i) (τ.θ i)
      Equivariant ((F g).marks i) j (r i) ∧
      (a i).At ((F g).pick i) j (τ.s i) (q w) (y i) ∧
      (x i).Sends ((F g).pick i) (τ.s i) w (y i)
        (GeneralLinearGroup.map (PadicInt.toZModPow (r i).len) (((F g).score j).g i))

theorem from_chosen (tr : S.Trace k) (hc : 0 < C)
    {lo : ℝ} (hl : 0 < lo) (hβ : ∀ g i, lo ≤ β g i) (h : HeightSpread S.U a)
    {x : ∀ i, (a i).SectorChart j (r i).len} (u : Chosen j r F β C x) :
    (stage F β C).Post (fun g => (F g).tint.reading ((F g).score j) r) := by
  obtain ⟨m,ok⟩ := staged_height h
  refine .base (Lineup.after_of_constant (.base (.seed x ?_)))
  rintro ⟨g,τ⟩
  obtain ⟨y,showing,eq⟩ := u g τ
  apply (Raw.Shows.run showing (fun i => relay (r i) (((F g).score j).g i))).congr_eventually
  filter_upwards [eq,ok,eventually_pod F β C tr hc hl (hβ g) m τ] with i hi ha hu
  let w := F g
  let z := sectorW (C * k.height i) (τ.θ i)
  change run (relay (r i) ((w.score j).g i)).toEquiv (w.marks i j (r i) (y i)) =
    (w.tint.arena i).shift ((a i).notesAt Therm.front (w.marks i) (w.pick i) (τ.s i)
      z j (r i) (x i)) Therm.front.l
  obtain ⟨hm,hy,send⟩ := hi
  have ec := code_eq (x i) ha hu hy send
  rw [independent hm ha _ _ hu hy,Hour.noteAt,Arena.shift_shift,neg_add_cancel,Arena.shift_zero]
  change (x i).code (w.pick i) (τ.s i) z (y i) = _ at ec
  rw [ec]
  rfl

def Physical : Prop :=
  ∀ j (r : ℕ → Region) [S.Brief r] {l h : ℝ}, S.Box r l h →
    ∃ x, Chosen j r F β C x

@[implicit_reducible] def markReading (tr : S.Trace k) (hc : 0 < C)
    {lo : ℝ} (hl : 0 < lo) (hβ : ∀ g i, lo ≤ β g i) (h : HeightSpread S.U a)
    (all : Physical F β C) :
    Reading (stage F β C) V.RankI where
  read j r _ g := (F g).tint.reading ((F g).score j) r
  post j r _ _ _ box :=
    (all j r box).elim (fun _ e => from_chosen j r F β C tr hc hl hβ h e)

end Display

namespace Device
variable {hi lo α C : ℝ} (x : Scoring a S) {O : Type*} (D : O → ∀ z, Device a k N hi z)

lemma realize_reading [Finite Z] (window : Window α lo hi)
    (t : Reading (Display.stage (showAt (lo := lo) x D) World.e C) V.RankI)
    (ht : ∀ w, t.table w = (showAt x D w).tint.table (showAt x D w).score) :
    RealizedActive t
      (fun o w => seen D o (showAt x D w).view) (P := fun i => (a i).leaf) x N lo hi := by
  intro o
  refine ⟨⋃ z, (D o z).bad,Set.countable_iUnion fun z => (D o z).assign.countable,?_⟩
  intro b inb safe e bounds lim
  have hb : b ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by linarith [(max_lt_iff.mp window.lower).1] : 0 < lo) inb.1, inb.2.trans window.upper⟩
  have ok (z) : b ∉ (D o z).bad := fun h => safe (Set.mem_iUnion.mpr ⟨z,h⟩)
  let w (z : Z) : World D lo := ⟨z,D o z,⟨o,rfl⟩,b,hb,inb,ok z,e,bounds,lim⟩
  refine ⟨⟨fun z => (D o z).pick,fun z => (D o z).tint hb (ok z)⟩,w,fun z =>
    ⟨⟨z,rfl⟩,rfl,rfl,rfl,(ht (w z)).symm,?_⟩⟩
  exact (D o z).cover b hb.1 inb.2.le window.upper

lemma compare_chosen [Finite Z] (tr : S.Trace k) (window : Window α lo hi)
    (hc : 0 < C) (f : Framed k Therm.front α (seen D))
    (spread : HeightSpread S.U a)
    (complete : Display.Physical (showAt (lo := lo) x D) World.e C)
    {B : Type} [Finite B] (q : B → Table S V.RankI → ℝ) (hq : ∀ b, Measurement (q b)) :
    ∃ A : Answer S k N (fun i => (a i).leaf),
      WeakTestAgreement False floor lo hi q A (fun z => x z (A.pick z)) := by
  have hl : 0 < lo := by linarith [(max_lt_iff.mp window.lower).1]
  let t := Display.markReading _ _ C tr hc hl (fun w i => (w.bounds i).1) spread complete
  exact compare_active tr window hc
    (matched_of_framed f (fun w : World D lo => (showAt x D w).view) World.e C)
    (realize_reading x D window t fun _ => rfl) q hq

end Device
end AbsoluteHodge.Bridge.PP
