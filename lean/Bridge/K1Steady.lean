module
public import Bridge.K1Primary
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExternalRay

/-! The three controlled vertices in a recovery experiment determine the
pointwise sector inequalities. Both comparisons use only CAT(0) convexity
and the orthogonal external ray through the edge. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter
open Schanuel.CAT Schanuel.Circuit Schanuel.Presentation HodgeBounds.DiagramBounds
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet

section
variable {X : Type*} [MetricSpace X] [Schanuel.CAT.Space X]

private theorem right_diagonal (o p e f : X)
    (perp : dist o p ^ 2 = dist o e ^ 2 + dist p e ^ 2) :
    dist e f ^ 2 ≤ dist p f ^ 2 + dist o f ^ 2 := by
  let t : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have a := cn o p t e
  have b := cn o p t f
  rw [dist_comm e o,dist_comm e p,perp] at a
  rw [dist_comm f o,dist_comm f p,perp] at b
  have ht : (t : ℝ) = 1/2 := rfl
  rw [ht] at a b
  have tri := dist_triangle e (chord o p t) f
  rw [dist_comm (chord o p t) f] at tri
  have sq := pow_le_pow_left₀ dist_nonneg tri 2
  nlinarith only [sq,a,b,sq_nonneg (dist e (chord o p t) - dist f (chord o p t))]

private theorem right_chords (o p e f y : X) (t : unitInterval)
    (leg : e = chord o y t)
    (perp : dist p y ^ 2 = dist p e ^ 2 + dist e y ^ 2) :
    dist p (chord f y t) ^ 2 ≤
      (1-(t:ℝ)) * dist p f ^ 2 + t * dist p e ^ 2 +
      (1-(t:ℝ))^2 * dist o f ^ 2 - (1-(t:ℝ)) * dist e f ^ 2 := by
  have a := cn f y t p
  have b := cn o y t f
  have h : dist e y = (1-(t:ℝ))*dist o y := by rw [leg,dist_chord_right]
  rw [perp,h] at a
  rw [← leg,dist_comm f e,dist_comm f o] at b
  have hp := sub_nonneg.mpr t.2.2
  linear_combination a + (1-(t:ℝ))*b

omit [Schanuel.CAT.Space X] in
private theorem small_turn {x y e : X} {m h : ℝ} (hm : 0 < m)
    (near : dist x y ≤ h * m) :
    |dist x e / m - dist y e / m| ≤ h := by
  rw [← sub_div,abs_div,abs_of_pos hm,div_le_iff₀ hm]
  exact (abs_dist_sub_le x y e).trans near

end

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy]
    [Fact (FlagTests.FlagTemplateLaws F.C)] {r : F.SynchronizedShift F.A}
    {s : Study r} {b : Study.Cast r} {θ : Torus}

private theorem control_sides {h : ℝ} (hk : 1 < F.k) (steady : s.Steady h b θ) :
    |dist (s.o b.n) (s.moved b.n θ) / uMac F.k b.n - s.amp b.n| ≤ h ∧
    |dist (s.peak b θ) (s.moved b.n θ) / uMac F.k b.n - s.radial b θ| ≤ h := by
  obtain ⟨U,_,moved,x,y⟩ := steady.action
  have a := small_turn (e := run U (s.edge b.n)) (uMac_pos hk b.n) x
  have c := small_turn (e := run U (s.edge b.n)) (uMac_pos hk b.n) y
  rw [dist_run] at a c
  rw [moved,s.amp_eq,s.radial_eq]
  exact ⟨a,c⟩

private theorem diagonal_bound (hk : 1 < F.k) (h : 0 ≤ s.J) (h' : 0 ≤ s.J') :
    (s.diag b.n θ)^2 ≤
      (dist (s.peak b θ) (s.moved b.n θ) / uMac F.k b.n)^2 +
      (dist (s.o b.n) (s.moved b.n θ) / uMac F.k b.n)^2 := by
  rw [s.diag_eq,div_pow,div_pow,div_pow,← add_div]
  exact div_le_div_of_nonneg_right
    (right_diagonal _ _ _ _ ((s.ruler hk h h').right b θ)) (sq_nonneg _)

private theorem fee_bound (h : 0 ≤ s.J) (h' : 0 ≤ s.J') (t : unitInterval) (ht : 0 < (t:ℝ)) :
    (s.fee b θ t)^2 ≤
      (1-(t:ℝ)) * (dist (s.peak b θ) (s.moved b.n θ) / uMac F.k b.n)^2 +
      t * (s.radial b θ)^2 +
      (1-(t:ℝ))^2 * (dist (s.o b.n) (s.moved b.n θ) / uMac F.k b.n)^2 -
      (1-(t:ℝ)) * (s.diag b.n θ)^2 := by
  have z := right_chords (s.o b.n) (s.peak b θ) (s.edge b.n) (s.moved b.n θ)
    (s.throw b.n t) t (s.shorten _ h h' t ht) (s.throw_sq b θ _)
  rw [Study.fee,s.recoup_eq,s.radial_eq,s.diag_eq]
  simp only [div_pow,← mul_div_assoc,← add_div,← sub_div]
  exact div_le_div_of_nonneg_right z (sq_nonneg _)


omit [Digit] [OriginalSpaceLaws] in
private theorem square_side {x y A h ε : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (bound : y ≤ A+1) (small : ε ≤ 1)
    (pay : ε * (2*A+3) ≤ h/4) (diff : |x-y| ≤ ε) : |x^2-y^2| ≤ h/4 := by
  rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  have u := (abs_le.mp diff).2
  exact (mul_le_mul_of_nonneg_right diff (add_nonneg hx hy)).trans
    ((mul_le_mul_of_nonneg_left (by linarith : x+y ≤ 2*A+3)
      ((abs_nonneg _).trans diff)).trans pay)

omit [Digit] [OriginalSpaceLaws] in
private theorem long_price {a p x y f d h : ℝ} {t : unitInterval}
    (pay : f^2 ≤ (1-(t:ℝ))*y^2 + t*p^2 + (1-(t:ℝ))^2*x^2 - (1-(t:ℝ))*d^2)
    (ho : |x^2-a^2| ≤ h/4) (hp : |y^2-p^2| ≤ h/4) :
    f^2 ≤ p^2 + (1-(t:ℝ))^2*a^2 - (1-(t:ℝ))*d^2 + h/2 := by
  have hpos := (abs_nonneg _).trans ho
  have ht := sub_nonneg.mpr t.2.2
  have o : (1-(t:ℝ))^2 * (x^2-a^2) ≤ h/4 := by
    exact (mul_le_mul_of_nonneg_left (abs_le.mp ho).2 (sq_nonneg _)).trans
      (mul_le_of_le_one_left hpos (by nlinarith [t.2.1,t.2.2]))
  have u : (1-(t:ℝ)) * (y^2-p^2) ≤ h/4 := by
    exact (mul_le_mul_of_nonneg_left (abs_le.mp hp).2 ht).trans
      (mul_le_of_le_one_left hpos (by linarith [t.2.1]))
  linarith only [pay,o,u]

set_option maxHeartbeats 750000 in
theorem score_of_steady {A h ε : ℝ} (hk : 1 < F.k) (hJ : 0 ≤ s.J) (hJ' : 0 ≤ s.J')
    (pos : 0 ≤ h) (cheap : ε ≤ h) (tiny : ε ≤ 1)
    (pay : ε * (2*A+3) ≤ h/4) (ha : s.amp b.n ≤ A)
    (steady : s.Steady ε b θ) :
    -h ≤ gap (s.amp b.n) (s.diag b.n) θ ∧ s.Scored h b θ := by
  have ar := steady.profile
  have m := (uMac_pos hk b.n).le
  have hr : 0 ≤ s.radial b θ := div_nonneg dist_nonneg m
  have ha' := s.amp_nonneg hk b.n
  have ha1 : s.amp b.n ≤ A+1 := by linarith only [ha]
  have hr1 : s.radial b θ ≤ A+1 := by linarith only [ha,tiny,(abs_le.mp ar).2]
  have sq := square_side hr ha' ha1 tiny pay ar
  obtain ⟨u,v⟩ := control_sides hk steady
  have os := square_side (div_nonneg dist_nonneg m) ha' ha1 tiny pay u
  have ps := square_side (div_nonneg dist_nonneg m) hr hr1 tiny pay v
  have price (t : unitInterval) (ht : 0 < (t:ℝ)) :=
    long_price (fee_bound (b := b) (θ := θ) hJ hJ' t ht) os ps
  refine ⟨?_,⟨⟨ar.trans cheap,?_⟩,sq.trans ?_,os.trans ?_,ps.trans ?_,?_,?_⟩⟩
  · unfold gap
    linarith only [pos,diagonal_bound (b := b) (θ := θ) hk hJ hJ',
      (abs_le.mp sq).2,(abs_le.mp os).2,(abs_le.mp ps).2]
  · obtain ⟨U,hu,he,l,r⟩ := steady.action
    exact ⟨U,hu,he,l.trans (mul_le_mul_of_nonneg_right cheap m),
      r.trans (mul_le_mul_of_nonneg_right cheap m)⟩
  · linarith only [pos]
  · linarith only [pos]
  · linarith only [pos]
  · intro t ht
    linarith only [price t ht,pos]
  · intro t ht
    unfold gap
    linarith only [price t ht,(abs_le.mp sq).2,pos]


def tolerance (A h : ℝ) := min (min h 1) (h / (4*(2*|A|+3)))

omit [Digit] [OriginalSpaceLaws] in
lemma tolerance_pos {A h : ℝ} (hh : 0 < h) : 0 < tolerance A h := by
  unfold tolerance
  positivity

omit [Digit] [OriginalSpaceLaws] in
lemma tolerance_pay {A h : ℝ} (hh : 0 < h) :
    tolerance A h * (2*A+3) ≤ h/4 := by
  have w : tolerance A h * (4*(2*|A|+3)) ≤ h :=
    (le_div_iff₀ (by positivity : 0 < 4*(2*|A|+3))).mp (min_le_right _ _)
  have hz := mul_le_mul_of_nonneg_left (le_abs_self A) (tolerance_pos (A := A) hh).le
  linarith only [w,hz]

theorem sector_of_steady {A h : ℝ} (hk : 1 < F.k) (hJ : 0 ≤ s.J) (hJ' : 0 ≤ s.J')
    (pos : 0 < h)
    (amp : ∀ n, s.amp n ≤ A)
    (cont : ∀ n, Continuous (s.diag n))
    (close : ∃ d > 0, ∀ n θ θ', dist θ' θ ≤ d → |s.diag n θ ^ 2 - s.diag n θ' ^ 2| ≤ h)
    (steady : ∀ θ, ∀ᶠ b in r.season.L, s.Steady (tolerance A h) b θ)
    (mean : ∀ᶠ n in atTop, ∀ x, 2 * (s.amp n)^2 ≤
      (∫ w, s.diag n (pair x w)^2 ∂circleMeasure) + h) :
    SectorTest s A h := by
  refine ⟨amp,cont,close,fun θ => ?_,mean⟩
  filter_upwards [steady θ] with b hb
  exact score_of_steady hk hJ hJ' pos.le
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    (tolerance_pay pos) (amp _) hb

end AbsoluteHodge.Bridge.K1
