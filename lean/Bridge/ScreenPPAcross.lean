module
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.SignDiamond
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MeasurementLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-! Derive uniform orbit and comparator bounds from the vector estimates. The same rate bounds work on every arena at a bounded width. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open Vec Grid

attribute [local instance] Vec.Speed.holds Vec.MoreSpeed.holds

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
    {P : PairGauge} {x y : Site A t} {w : ℝ}

private def gridFee (w : ℝ) := 1000 * (1 + (200 * w)^2)

omit [Digit] in
private lemma gridFee_ge (w : ℝ) : 4 ≤ gridFee w := by
  unfold gridFee
  nlinarith [sq_nonneg (200 * w)]

omit [Digit] in
private lemma self_le_fee (wu : t.width ≤ w) :
    200 * t.width ≤ gridFee w := by
  unfold gridFee
  nlinarith [sq_nonneg (200 * w - 1)]

variable [Meter]

private lemma price_limit (wu : t.width ≤ w) (hP : Matches P) (e : Vec.Edge x y) :
    1000 * (P.H x y + (100 * t.width)^2) ≤ gridFee w * (P.H x y + 1) := by
  have h := (Meter.atA hP).nonneg (Meter.formulas.arc_of e)
  have a := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) t.width_nonneg)
    (show 100 * t.width ≤ 200 * w by linarith [t.width_nonneg]) 2
  unfold gridFee
  nlinarith [mul_nonneg (sq_nonneg (200 * w)) h]

variable [Vec.Diamonds] [Flat]

private lemma graph_bounds (wu : t.width ≤ w) (hP : Matches P) (hx : Ready x) (hy : Ready y)
    (h : PairLip x y) {R : ℝ} (hR : 0 < R) :
    let lo := x.normalizedLow y
    let hi := x.normalizedHigh y
    let C := (Flat.graphs R hR).choose * gridFee w
    let ε := C * (P.H x y + 1)
    (P.X lo y ≤ gridFee w * (P.H x y + 1)) ∧
    StateSpace.Interpolates true lo y R ε 1 ∧
    StateSpace.Interpolates true x hi R ε 1 ∧
    StateSpace.Interpolates false lo x R ε 1 ∧
    StateSpace.Interpolates false y hi R ε 1 := by
  have e : Vec.Edge x y := ⟨hx.maxwell,hy.maxwell,h⟩
  have f := (Diamonds.atA hP).diamond' e (Speed.atA.local_dial hx.maxwell hx.localized)
  have g := (Diamonds.atA hP).other e (Speed.atA.local_dial hy.maxwell hy.localized)
  have go := price_limit wu hP e
  have fee {a b : Site A t} (h : Vec.Edge a b)
      (q : P.X a b + P.Y a b ≤ 1000 * (P.H x y + (100 * t.width)^2)) :
      P.X a b ≤ gridFee w * (P.H x y + 1) ∧
      P.Y a b ≤ gridFee w * (P.H x y + 1) :=
    ⟨(le_add_of_nonneg_right ((Meter.atA hP).psd h 0 1)).trans (q.trans go),
     (le_add_of_nonneg_left ((Meter.atA hP).psd h 1 0)).trans (q.trans go)⟩
  have hh := (Flat.graphs R hR).choose_spec
  have gd := hh.2 hP g.lo_edge
  have fu := hh.2 hP f.hi_edge
  have fd := hh.2 hP f.lo_edge
  have gu := hh.2 hP g.hi_edge
  refine ⟨(fee g.lo_edge g.lo_XY).1, gd.1.weaken zero_le_one ?_, fu.1.weaken zero_le_one ?_,
    fd.2.weaken zero_le_one ?_, gu.2.weaken zero_le_one ?_⟩ <;>
      rw [one_mul, mul_assoc] <;> apply mul_le_mul_of_nonneg_left _ hh.1.le
  · exact (fee g.lo_edge g.lo_XY).1
  · exact (fee f.hi_edge f.hi_XY).1
  · exact (fee f.lo_edge f.lo_XY).2
  · exact (fee g.hi_edge g.hi_XY).2

private def gridRate (w : ℝ) : GridRateBounds where
  orbit n := (n : ℝ)^2 * (100 * w + 1)
  fee := gridFee w
  fee_one := (by norm_num : (1 : ℝ) ≤ 4).trans (gridFee_ge w)
  disk R := if h : 0 < R then (Flat.graphs R h).choose * gridFee w else 0

omit [Digit] [Meter] [Vec.Diamonds] in
private lemma lower_fee {C : ℝ} (w : ℝ) (h : 0 ≤ C) :
    loss true * C ≤ (gridRate w).fee * C ∧ loss true * (C + C) ≤ (gridRate w).fee * C := by
  have q := mul_le_mul_of_nonneg_right (gridFee_ge w) h
  change 2 * C ≤ gridFee w * C ∧ 2 * (C + C) ≤ gridFee w * C
  constructor <;> linarith

omit [Meter] [Vec.Diamonds] [A.Spry] in
private lemma outputs {x y z : Site A t} (hx : Ready x) (hy : Ready y) (hz : Ready z)
    {C : ℝ} (h : ShearBound x z C) (k : ShearBound y z C) (w : ℝ) (high : Bool) :
    ShearBound (output high x y) z ((gridRate w).fee * C) := by
    have r := Speed.atA.shear_out hx.maxwell hy.maxwell hz.maxwell true
    have g := lower_fee w h.1
    cases high <;> simp only [output, Bool.false_eq_true, ↓reduceIte]
    · exact MoreSpeed.atA.shear_mono (r.sum h k) g.2
    · exact MoreSpeed.atA.shear_mono (r.left h) g.1

omit [Meter] [Vec.Diamonds] [A.Spry] in
private lemma inputs {x y z : Site A t} (hx : Ready x) (hy : Ready y) (hz : Ready z)
    {C : ℝ} (h : ShearBound z x C) (k : ShearBound z y C) (w : ℝ) (high : Bool) :
    ShearBound z (output high x y) ((gridRate w).fee * C) := by
    have r := Speed.atA.shear_in hx.maxwell hy.maxwell hz.maxwell true
    have g := lower_fee w h.1
    cases high <;> simp only [output, Bool.false_eq_true, ↓reduceIte]
    · exact MoreSpeed.atA.shear_mono (r.left h) g.1
    · exact MoreSpeed.atA.shear_mono (r.sum h k) g.2

omit [Vec.Diamonds] [Flat] in
private lemma comparisons [Vec.Laws] (hP : Matches P) {x y u v : Site A t}
    (hx : Ready x) (hy : Ready y) (hu : Ready u) (hv : Ready v)
    (h : PairLip x u) (k : PairLip y v) (high : Bool) :
    P.H (output high x y) (output high u v) ≤ P.H x u + P.H y v := by
    have a := Meter.formulas.arc_of ⟨hx.maxwell,hu.maxwell,h⟩
    have b := Meter.formulas.arc_of ⟨hy.maxwell,hv.maxwell,k⟩
    have p := (Laws.atA hP).compare a b true
    have q := Laws.domains.arc.compare a b true
    cases high <;> simp only [output, Bool.false_eq_true, ↓reduceIte]
    · exact (le_add_of_nonneg_right ((Meter.atA hP).nonneg q.2)).trans p
    · exact (le_add_of_nonneg_left ((Meter.atA hP).nonneg q.1)).trans p

private lemma reduced (wu : t.width ≤ w) (hP : Matches P)
    (hx : Ready x) (hy : Ready y) (h : PairLip x y) {R : ℝ} (hR : 0 < R) :
    let lo := x.normalizedLow y
    let hi := x.normalizedHigh y
    let ε := (gridRate w).disk R * (P.H x y + 1)
    StateSpace.Interpolates true lo y R ε 1 ∧
    StateSpace.Interpolates true x hi R ε 1 ∧
    StateSpace.Interpolates false lo x R ε 1 ∧
    StateSpace.Interpolates false y hi R ε 1 := by
    simp only [gridRate, hR, ↓reduceDIte]
    exact (graph_bounds wu hP hx hy h hR).2

private lemma make_grid [Vec.Laws] (wu : t.width ≤ w) (hP : Matches P) :
    HodgeGridConstruction P A t (gridRate w) where
  shear {_} _ _ {_} _ {_} g {_ _} ne := MoreSpeed.atA.pair_shear (Speed.atA.family_pair g ne)
  orbit {I} _ _ {f} h {C} hC a := by
    have hD := mul_nonneg (by norm_num : (0:ℝ) ≤ 100) t.width_nonneg
    have hB : 100 * t.width ≤ 100 * w + C := by linarith
    have hE : C ≤ 100 * w + C := by linarith
    have hQ (i) : DilationSpeedBound (f i) (100 * w + C) := by
      have hi := Speed.atA.local_dial (h i).maxwell (h i).localized
      exact ⟨hD.trans hB, fun s =>
        (hi.2 s).trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _))⟩
    apply MoreSpeed.atA.orbitMono
      (Speed.atA.family_of f (hC.trans hE) (fun i => (h i).maxwell) hQ
        (fun i j _ => MoreSpeed.atA.shear_mono (a i j) hE))
    simp only [gridRate, Nat.card_eq_fintype_card, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [mul_nonneg (t.width_nonneg.trans wu) hC]
  shear_self h := MoreSpeed.atA.shear_mono
    (Speed.atA.localized_shear h.maxwell h.localized) (self_le_fee wu)
  X_self {x} h := by
    have d := Speed.atA.local_dial h.maxwell h.localized
    have e : Vec.Edge x x := ⟨h.maxwell,h.maxwell,_,Speed.atA.pair_self h.maxwell d⟩
    have z := ((Diamonds.atA hP).shear e (Speed.atA.localized_shear h.maxwell h.localized)).1
    refine z.trans ?_
    change 2 * (200 * t.width)^2 ≤ gridFee w
    unfold gridFee
    nlinarith [pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 200) t.width_nonneg)
      (show 200 * t.width ≤ 200 * w by linarith) 2, sq_nonneg (200 * w)]
  out_left {_ _ _} hx hy hz {_} h k high := outputs hx hy hz h k w high
  out_right {_ _ _} hx hy hz {_} h k high := inputs hx hy hz h k w high
  nonneg hx hy h := (Meter.atA hP).nonneg
    (Meter.formulas.arc_of ⟨hx.maxwell,hy.maxwell,h⟩)
  parallel hx hy hu hv h k high := comparisons hP hx hy hu hv h k high
  row hx hy h := (graph_bounds wu hP hx hy h zero_lt_one).1
  diamond hx hy h R hR := reduced wu hP hx hy h hR

omit [Digit] in
theorem orbital_rates [Vec.Laws] : OrbitRateBound := by
  intro _ w
  exact ⟨gridRate w, fun A _ _ _ P t hP wu => make_grid wu hP⟩

end AbsoluteHodge.Bridge.PP
