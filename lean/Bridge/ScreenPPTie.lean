module
public import Bridge.ScreenPPTones

/-! Equal-cost optimizers give the same ordered band whenever they are pure and lie locally above the same marker. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter _root_.Topology LimitStates CuspComparison FullBand Arena
open scoped Alphabet

attribute [local instance] FullBandLaws.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {I : Type} [Fintype I] {κ : Type} [Finite κ]
    {x y : Raw B.deep (FullLabels I)} {q : κ → Query I}
    {m : ∀ i, Meter (B.arena i)} {a b g : FullBand B t I}

abbrev Listens (K : LogScale B.U) (m : ∀ i, Meter (B.arena i)) (q : κ → Query I) :=
  Round B.deep.U (depthK (B:=B) K) (fun i => m i.1)
    (fun i => radial i.2) (fun _ (j : κ) => ask (q j))

omit [Finite κ] in
lemma lift_round (s : AsymptoticMeasurements B.U K.height m)
    (r : Round (CuspComparison.full B.U) (fun p => K.height p.1) (fun p => m p.1)
      (fun p => radial p.2) (fun _ (j : κ) => ask (q j))) : Listens K m q := by
  have h := depth_season s
  obtain ⟨l,d,c,g⟩ := r.blocks
  exact ⟨h.grows, cost h.laws, l,d,c,Inner.via_limit _ default g⟩

structure Heard (K : LogScale B.U) (m : ∀ i, Meter (B.arena i)) (q : κ → Query I)
    (a : FullBand B t I) : Prop where
  shows : ∃ x : Raw B.deep (FullLabels I), x.Shows a.full ∧
    x.Caps t.l t.u ∧ ∀ j, scan K m t x (q j)

lemma full_caps (f : BandFamily B t I) : f.full.Caps t.l t.u :=
  .of_forall fun i => caps_restrict (radial i.2) (f i.1)

omit [Finite κ] in
lemma heard {f : BandFamily B t I} (h : f.Shows a)
    (p : ∀ j, scan K m t f.full (q j)) : Heard K m q a :=
  ⟨f.full,h.full,full_caps f,p⟩

omit [Finite κ] in
lemma Heard.up (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : Heard K m q a) (le : a ≤ b) {f : BandFamily B t I} (g : f.Shows b) :
    ∀ j, scan K m t f.full (q j) := by
  obtain ⟨x,r,c,w⟩ := h.shows
  exact fun j => scan_up tr s le r g.full c (full_caps f) (w j)

lemma Heard.test (tr : B.Trace K) (r : Listens K m q) (hg : g.StepAt 0)
    (h : Heard K m q a) (d : a.sq g ≤ algebraMap ℝ _ (r.goal t)) (l : a.Local g) :
    a.sq g = algebraMap ℝ _ (r.goal t) ∧
    ∃ x : Raw B.deep (FullLabels I), x.Shows a.full ∧ r.Wins t x := by
  obtain ⟨x,rp,c,w⟩ := h.shows
  have p : r.Plays t x := ⟨c.mono (fun _ hi => hi.lower),w⟩
  have hp : 0 ≤ (a.sq g).toReal := by
    apply (algebraMap_strictMono (Ht B.U)).le_iff_le.mp
    rw [l.lift_sq, map_zero]
    exact FullBand.sq_nonneg ..
  rw [← fullIn_default] at rp
  have qx := (step_rate tr (x:=x) (u:=default) rp hg hp).mpr l.lift_sq.symm
  obtain ⟨f,hf,e⟩ := p.floor
  have lb := le_of_tendsto_of_tendsto hf qx e
  have ub := (algebraMap_strictMono (Ht B.U)).le_iff_le.mp (l.lift_sq.trans_le d)
  have z := le_antisymm ub lb
  rw [z] at qx
  rw [fullIn_default] at rp
  exact ⟨by rw [← z,l.lift_sq], x,rp,p,qx⟩

lemma faint_zero (tr : B.Trace K) (hx : x.Shows a.full) (hy : y.Shows b.full)
    (h : Faint B.deep.U (depthK (B:=B) K) (fun i => dist (x i) (y i))) :
    a.sq b = 0 := by
  rw [← fullIn_default] at hx hy
  rw [← map_zero (algebraMap ℝ (Ht B.U)), ← deepRate_iff tr (x:=x) (y:=y) (u:=default) hx hy]
  have q := h.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at q
  apply q.congr
  intro i
  rw [div_pow, Real.sq_sqrt (tr.log_pos i.1).le]

lemma le_of_silent (hg : g.Pure) (pa : a.Pure) (ha : g ≤ a) (hb : g ≤ b)
    (la : a.Local g) (d : a.sq b = 0) : a ≤ b := by
  obtain ⟨r,h⟩ := (Local.iff_of_le ha).mp la.symm
  apply full_le_full.mp
  have p := pa default
  have u := hg default
  rw [fullIn_default] at p u
  refine p.le_of_local u (full_le_full.mpr ha)
    (full_le_full.mpr hb) (fun _ e => Obj.shift_le_of_sq_eq_zero ?_ e) ⟨r,?_⟩
  · rw [full_sq,d,map_zero]
  · rw [full_length_sub,← B.below_real]
    exact B.below_le.mpr h

lemma same_winners (tr : B.Trace K) (r : Listens K m q) (hg : g.StepAt 0)
    (h : Heard K m q a) (k : Heard K m q b)
    (pa : a.Pure) (pb : b.Pure) (ha : g ≤ a) (hb : g ≤ b)
    (la : a.Local g) (lb : b.Local g)
    (d : a.sq g ≤ algebraMap ℝ _ (r.goal t)) (e : b.sq g ≤ algebraMap ℝ _ (r.goal t)) :
    a = b := by
  obtain ⟨_,x,s,t⟩ := h.test tr r hg d la
  obtain ⟨_,y,u,v⟩ := k.test tr r hg e lb
  exact le_antisymm (le_of_silent hg.pure pa ha hb la (faint_zero tr s u (t.near v)))
    (le_of_silent hg.pure pb hb ha lb (faint_zero tr u s (v.near t)))

end AbsoluteHodge.Bridge.PP
