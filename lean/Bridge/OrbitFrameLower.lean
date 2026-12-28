module
public import Bridge.OrbitFrameHeight
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.MarkEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleBounds

/-! Exact strict image and quantitative lower bound for a finite band. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.OrbitFrame
open Matrix Filter Isolate
open OAI.NumberTheory.Transcendence MumfordTate.Spec Schanuel.MovingFlags
open PeriodBounds PeriodBounds.FlagInterpolation PeriodBounds.LimitStates
open PeriodBounds.SchwarzBounds PeriodBounds.DigitWindows
open scoped Alphabet
variable [Digit] [Arena.Facts] {S : Scale ℕ} {K : LogScale S.U} {N : ℕ}
    {n : Type} [Fintype n] {H : ℕ → Region} [S.Brief H] {l r : ℝ}

theorem obj_size (t : Tint S K N) {X : Pack S.U n} (hx : X.Valid N)
    (hw : X.wt = 0) (hbox : S.Box H l r)
    (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r) :
    t.C.size (t.obj H X) = 2 * Fintype.card n * r + t.L.form X := by
  have hb : InScale 0 X.wt := by rw [hw];intro i;simp
  have hd : Wide t.B N 0 H := wide_box hbox hl hr
  have he := t.lights.toRanged.length_box hx hb hd hbox
  have h' : (t.L.obj H X).length.toReal -
      Therm.front.l * t.B.span (fun j => CTag n (H j)) =
      Therm.front.width * (2 * Fintype.card n * r + t.L.form X) := by
    apply (algebraMap_strictMono (Ht t.B.U)).injective
    rw [map_sub,Obj.lift_length,← Obj.length_anchor_eq]
    exact he
  change (t.L.obj H X).size Therm.front.l Therm.front.u = _
  rw [Obj.size,div_eq_iff (sub_pos.mpr Therm.front_lt).ne',mul_comm _ (Therm.front.u - Therm.front.l)]
  exact h'

variable [DecidableEq n] {q : ℕ} [NeZero q] {B : ℕ → Matrix (Fin q) n ℤ}
    {G : Filtration n} {π : Proj n q} {L : Lift n q} {e : n → ℤ} {A : Pairing n}

theorem Normal.form_bound {k : ℕ → ℝ} (h : Normal k B G π L) (hg : A.Pure G)
    (t : Tint S K N) :
    2 * t.L.ηs * ((q:ℝ)-1) ≤ t.L.form (target S.U B G π L) := by
  rw [target,Lamp.form_two,active_height]
  simp only [Pi.zero_apply,Int.cast_zero,Finset.sum_const_zero,neg_zero,zero_add,
    Int.cast_sub,Int.cast_natCast,Int.cast_one]
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (t.lights.le.trans t.lights.limit)))
    (by exact_mod_cast h.dormant_height hg S.U))

theorem Normal.obj_back (h : Normal K.height B G π L) (hu : (S.U : Filter ℕ) ≤ atTop)
    (hg : A.Pure G) (h0 : ∀ j, B j 0 = e) (t : Tint S K N)
    (hn : 1 ≤ N) (ha : A.L ≤ N) (hbox : S.Box H l r)
    (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r) :
    t.C.back (fun j => copZ (H j) (B j)ᵀ) (t.obj H (source S.U e A.L G π L)) =
      t.obj H (target S.U B G π L) := by
  apply Subtype.ext
  refine (t.B.back_val Therm.front_lt _ _).trans ?_
  rw [DigitWindows.copZ_dual]
  have hd : Wide t.B N 0 H := wide_box hbox hl hr
  exact t.lights.onto B (source_valid S.U e hg π L hn ha) (h.target_valid S.U hg hn ha)
    (h.onto hu hg h0 t.ξ) (fun _ => by simp [source,Pack.two])
    (fun _ => by simp [target,Pack.two]) hd

theorem Normal.lower (h : Normal K.height B G π L) (hu : (S.U : Filter ℕ) ≤ atTop)
    (hg : A.Pure G) (h0 : ∀ j, B j 0 = e) (t : Tint S K N)
    (hn : 1 ≤ N) (ha : A.L ≤ N) (hbox : S.Box H l r)
    (hl : l ≤ -horizon N 0) (hr : horizon N 0 ≤ r)
    {Y : t.C.Obj (fun j => CTag n (H j))}
    (hy : t.obj H (source S.U e A.L G π L) ≤ Y) :
    2 * q * r + 2 * t.L.ηs * ((q:ℝ)-1) ≤
      t.C.size (t.C.back (fun j => copZ (H j) (B j)ᵀ) Y) := by
  refine le_trans ?_ (t.C.size_strictMono.monotone (t.C.back_mono _ hy))
  rw [h.obj_back hu hg h0 t hn ha hbox hl hr,
    obj_size t (h.target_valid S.U hg hn ha) rfl hbox hl hr,Fintype.card_fin]
  exact add_le_add le_rfl (h.form_bound hg t)

end AbsoluteHodge.Bridge.OrbitFrame
