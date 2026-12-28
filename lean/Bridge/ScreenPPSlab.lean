module
public import Bridge.ScreenPPDiamond

/-! Propagate resolution through signed cells, enlarging the band by five units per step. This proves the finite resolution assertion for the full grid. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open StateSpace Filter LimitStates FlagInterpolation FullBand

open Grid
open scoped Alphabet Topology

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch]
    {t : Therm} {K : LogScale B.U} {P : PairGauge}
    {N : ℕ} {speed : ℕ → ℝ} {W : Square B t}
    {i j : ℤ × ℤ} {θ : ℝ}
variable {J : Ω → Region} {l u : ℝ}

omit [B.VanishingBatch] in
lemma widen_box (tr : B.Trace K) (h : B.Box J l u) :
    B.Box (enlarged K J) (l - 5) (u + 5) := by
  have hd : B.AtDigit (fun i => (margin (K.height i) : ℤ)) 5 := by
    have e : (fun i => (margin (K.height i) : ℤ)) =
        (fun i => Digit.place K 0 i - Digit.place K (-5) i) := by
      ext i
      rw [Digit.place_zero, Digit.place, Digit.index, neg_mul, neg_div, Int.floor_neg,
          zero_sub, neg_neg, margin, Int.natCast_ceil_eq_ceil]
      exact div_nonneg (mul_nonneg (by norm_num) (tr.log_pos _).le) Digit.log_base_pos.le
    rw [e]
    simpa only [sub_neg_eq_add, zero_add] using (tr.place_at 0).sub (tr.place_at (-5))
  exact ⟨h.lo.sub hd, h.hi.add hd⟩

section
variable [FullBand.Core]

def slab (W : Square B t) (N n : ℕ) (J : Ω → Region) : Prop :=
  ∀ ⦃i j⦄, In N i → In N j → i ⋖ j → -(n : ℤ) ≤ Grid.total i → Grid.total j ≤ n + 2 →
    (W.node i).Resolved (W.node j) J

omit [B.VanishingBatch] in
lemma grid_joint (g : Grid.Core P K N speed W) {k : ℤ × ℤ}
    (hi : In N i) (hj : In N j) (hk : In N k) :
    JointLocality K (W.raw i) (W.raw j) (W.raw k) := by
  have he : (fun a => W.raw (![i,j,k] a)) = ![W.raw i, W.raw j, W.raw k] := by
    ext a
    fin_cases a <;> rfl
  have hr := g.rate ![i,j,k] (by intro a; fin_cases a <;> assumption)
  rw [he] at hr
  exact ⟨_, hr⟩

lemma grid_cross (g : Grid.Core P K N speed W) (s : Signs P B K t)
    (hi : In N i) (hj : In N j) (d : j = i + (1,1))
    (h : (∀ ⦃k⦄, In N k → i ⋖ k → (W.node i).Resolved (W.node k) J) ∨
         (∀ ⦃k⦄, In N k → k ⋖ j → (W.node k).Resolved (W.node j) J)) :
    (W.node i).Resolved (W.node j) (enlarged K J) := by
  subst j
  let b := i + (1,0)
  let c := i + (0,1)
  have ib : i ⋖ b := cover_iff.mpr (.inl rfl)
  have ic : i ⋖ c := cover_iff.mpr (.inr rfl)
  have bj : i + (1,1) = b + (0,1) := by simp [b, add_assoc]
  have cj : i + (1,1) = c + (1,0) := by simp [c, add_assoc]
  have eb : b ⋖ i + (1,1) := cover_iff.mpr (.inr bj)
  have ec : c ⋖ i + (1,1) := cover_iff.mpr (.inl cj)
  have hb := hi.between hj ib.le eb.le
  have hc := hi.between hj ic.le ec.le
  have ie : b ⊓ c = i := by ext <;> simp [b, c]
  have je : b ⊔ c = i + (1,1) := by ext <;> simp [b, c]
  have hm := g.meet hb hc
  have hn := g.join hb hc
  rw [ie] at hm
  rw [je] at hn
  rw [← hm, ← hn]
  rcases h with h | h
  · have he := (s.leaving (g.good hi) (g.good hb) (g.good hc) (grid_joint g hi hb hc)
      (g.saturated hi hb ib.le) (g.saturated hi hc ic.le)
      (g.right hi hb rfl).signed (g.up hi hc rfl).signed).2
    exact (he.restriction (h hb ib) (h hc ic)).1
  · have he := (s.entering (g.good hj) (g.good hc) (g.good hb) (grid_joint g hj hc hb)
      (g.saturated hc hj ec.le) (g.saturated hb hj eb.le)
      (g.right hc hj cj).signed (g.up hb hj bj).signed).2
    rw [inf_comm, sup_comm]
    exact (he.restriction (h hc ec).symm (h hb eb).symm).1

end

variable [Lens]

lemma slab_zero (g : Grid.Core P K N speed W)
    (a : ∀ ⦃i⦄, In N i → Grid.total i = 0 → (W.node i).Profile 0)
    (b : ∀ ⦃i⦄, In N i → Grid.total i = 2 → (W.node i).Profile (-1))
    (box : B.Box J (-1) 0) : slab W N 0 J := by
  have pair {u v} (hu : In N u) (hv : In N v) (eu : Grid.total u = 0)
      (ev : Grid.total v = 2) : (W.node u).Resolved (W.node v) J := by
    rw [resolved_gain, profile_gain (a hu eu) box, profile_gain (b hv ev) box,
      g.length_sub hv hu, eu, ev]
    norm_num [Nat.card_prod, mul_comm]
  intro i j hi hj edge lo up
  have e := total_cover edge
  have h : 1 ≤ N := g.size
  simp only [Grid.total, In] at hi hj e lo up
  by_cases z : i.1 + i.2 = 0
  · obtain ⟨v, hv, e', h'⟩ : ∃ v, In N v ∧ Grid.total v = 2 ∧ j ≤ v := by
      by_cases q : j.1 < N
      · exact ⟨(j.1+1,j.2), by simp only [In, Grid.total, Prod.le_def]; omega⟩
      · exact ⟨(j.1,j.2+1), by simp only [In, Grid.total, Prod.le_def]; omega⟩
    have hij := g.mono (i := i) (j := j) hi hj edge.le
    have hjv := g.mono (i := j) hj hv h'
    exact (pair (u := i) hi hv z e').sub ⟨le_rfl, hij.trans hjv⟩ ⟨hij, hjv⟩
  · let u := (i.1 - 1, i.2)
    have hu : In N u := by simp only [In, u]; omega
    have h' : u ≤ i := by simp [u, Prod.le_def]
    have eu : Grid.total u = 0 := by simp only [Grid.total, u]; omega
    have ej : Grid.total j = 2 := by unfold Grid.total; omega
    have hui := g.mono hu (j := i) hi h'
    have hij := g.mono (i := i) (j := j) hi hj edge.le
    exact (pair hu (v := j) hj eu ej).sub ⟨hui, hij⟩ ⟨hui.trans hij, le_rfl⟩

lemma slab_step (g : Grid.Core P K N speed W) (s : Signs P B K t)
    {n : ℕ} (r : slab W N n J) : slab W N (n + 1) (enlarged K J) := by
  intro i j hi hj edge lo up
  have e := total_cover edge
  have hi' := hi
  have hj' := hj
  simp only [In] at hi' hj'
  by_cases hl : -(n : ℤ) ≤ Grid.total i
  · by_cases hu : Grid.total j ≤ n + 2
    · exact (r hi hj edge hl hu).enlarge (g.mono hi hj edge.le)
        (.of_forall fun _ => Region.le_widen _ _)
    let u := (j.1 - 1, j.2 - 1)
    have pu : Grid.total u = Grid.total j - 2 := by simp only [u, Grid.total]; omega
    have ku : In N u := by
      simp only [Grid.total] at hu
      simp only [In, u]; omega
    have ui : u ≤ i := by
      rcases cover_iff.mp edge with ej | ej <;> simp [u, Prod.le_def, ej]
    have d : j = u + (1,1) := by ext <;> simp [u]
    have h := grid_cross (J := J) g s ku hj d (.inl fun k hk ek =>
      r ku hk ek (by omega) (by have := total_cover ek; omega))
    have x := g.mono ku hi ui
    have y := g.mono hi hj edge.le
    exact h.sub ⟨x,y⟩ ⟨x.trans y, le_rfl⟩
  · let v := i + (1,1)
    have pv : Grid.total v = Grid.total i + 2 := by simp only [v, Grid.total, Prod.fst_add, Prod.snd_add]; omega
    have kv : In N v := by
      simp only [Grid.total] at hl
      simp only [In, v, Prod.fst_add, Prod.snd_add]; omega
    have jv : j ≤ v := by
      rcases cover_iff.mp edge with ej | ej <;> simp [v, Prod.le_def, ej]
    have h := grid_cross (J := J) g s hi kv rfl (.inr fun k hk ek =>
      r hk kv ek (by have := total_cover ek; omega) (by omega))
    have x := g.mono hi hj edge.le
    have y := g.mono hj kv jv
    exact h.sub ⟨le_rfl, x.trans y⟩ ⟨x,y⟩

lemma slab_resolved (tr : B.Trace K) (g : Grid.Core P K N speed W)
    (s : Signs P B K t)
    (a : ∀ ⦃i⦄, In N i → Grid.total i = 0 → (W.node i).Profile 0)
    (b : ∀ ⦃i⦄, In N i → Grid.total i = 2 → (W.node i).Profile (-1))
    (box : B.Box J l u) (lo : l ≤ -Grid.radius N) (up : Grid.radius N ≤ u) :
    (W.node (bottom N)).Resolved (W.node (top N)) J := by
  have hh (n : ℕ) : ∃ H, B.Box H (-1 - 5 * n) (5 * n) ∧ slab W N n H := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, mul_zero, sub_zero]
      have h := tr.macro_box (by norm_num : (-1 : ℝ) ≤ 0)
      exact ⟨_, h, slab_zero g a b h⟩
    | succ n ih =>
      obtain ⟨H, hH, r⟩ := ih
      refine ⟨_, ?_, slab_step g s r⟩
      convert widen_box tr hH using 1 <;> push_cast <;> ring
  obtain ⟨H, hH, r⟩ := hh (2 * N)
  have ht := in_top N
  have hb := in_bottom N
  have h : (W.node (bottom N)).Resolved (W.node (top N)) H := by
    refine rise hb (fun x => (W.node (bottom N)).Resolved (W.node x) H)
      (.refl _ _) ?_ ht ht.lower
    intro i j hi hj _ cov e
    refine e.trans (r hi hj cov ?_ ?_) <;> simp only [In, Grid.total] at hi hj ⊢ <;> omega
  apply h.weaken (g.mono hb ht ht.lower)
  · rw [box.coordLo, hH.coordLo]
    apply algebraMap_mono
    unfold Grid.radius at lo
    push_cast
    linarith
  · rw [box.coordHi, hH.coordHi]
    apply algebraMap_mono
    unfold Grid.radius at up
    push_cast
    linarith

theorem grid_built [Nesting] (tr : B.Trace K) (g : Grid.Core P K N speed W)
    (s : Signs P B K t) (rank : RankTwo B P K) (cost : Conserves B P K)
    {m z p q : ComplexBand B t Unit} (mark : Mark W m z p q) (ctr : Center m z p q) :
    Built P K N speed W := by
  obtain ⟨a,b⟩ := profile_pair tr g rank mark ctr
  refine ⟨g, a, b, fun _ _ _ => slab_resolved tr g s a b, ?_⟩
  intro i j i' j' h h' z hz
  exact cost g.width (cheap_diag tr g h) (cheap_diag tr g h') z hz

end AbsoluteHodge.Bridge.PP
