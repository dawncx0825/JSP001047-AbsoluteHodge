module
public import Bridge.ScreenPPJoined
public import Bridge.ScreenPPStripes
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparisonProofs

/-! Apply the slot length estimate to the full radial representative. Transfer the full length gain to every box with limiting endpoints minus one and zero. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Filter _root_.Topology LimitStates CuspComparison FullBand
open scoped Alphabet

attribute [local instance] FullBandLaws.holds FullBand.Nesting.holds

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {K : LogScale B.U} {a : Activation B} {m : ∀ i, Meter (B.arena i)}

def pocket {l : Ultrafilter Ω} (K : LogScale l) : Ω → Region :=
  fun i => Region.dark (seat (K.height i))

omit [B.VanishingBatch] in
lemma pocket_box (tr : B.Trace K) : B.Box (pocket K) (-1) 0 := by
  have hz := ((seat_like K.grows).log K.grows).neg
  constructor
  · apply hz.congr
    intro i
    rw [Real.log_pow, div_eq_mul_inv, tr.weight]
    simp only [pocket, Region.dark, Int.cast_neg, Int.cast_natCast]
    ring
  · apply tendsto_const_nhds.congr
    intro i
    simp [pocket,Region.dark]

lemma slot_length (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    {f : BandFamily B t Unit} {x : FullBand B t Unit} (hx : f.Shows x)
    (h : scan K m t f.full reQ) :
    (x.onBand (pocket K)).length = algebraMap ℝ _ t.u := by
  let k := depthK (B:=B) K
  let y := f.full
  let lead := Function.Embedding.refl Unit
  let X : Ω × ℕ → DigitBand Unit := fun p => radial p.2
  let J (p : Ω × ℕ) := (pocket K p.1).all Unit
  let Z (i : Ω × ℕ) (_ : Unit) : Labels (X i) → ℂ := ask reQ
  have g := depth_season s
  have d := seat_like g.grows
  have hit : ∀ᶠ i in B.deep.U, Blocks lead (seat (k i)) 0 (Z i) :=
    Inner.via_limit B.U default (.of_forall fun i =>
      (eventually_ge_atTop (seat (K.height i))).mono fun _ he =>
        coord_blocks (Straddles.radial' he))
  have e := (cost g.laws g.grows t X (fun _ => lead) (fun i => seat (k i)) 0 Z
      le_rfl d hit y ⟨(full_caps f).mono (fun _ a => a.lower), fun _ => h.weaken⟩).2.2.1
      ((full_caps f).mono (fun _ a => a.upper))
  have same (i : Ω × ℕ) :
      (B.arena i.1).length (slotState lead (seat (k i)) (y i)) =
      (B.arena i.1).length (y.window J i) := by
    have eq : slot (X i) lead (seat (k i)) = J i := by
      funext j
      exact slot_on _ lead _ j
    exact congrArg (fun E => (B.deep.arena i).length (y.window (fun _ => E) i)) eq
  have conv : Tendsto (fun i => (B.deep.arena i).length (y.window J i) / Real.log (k i))
      B.deep.U (𝓝 t.u) := by
    have z := e.add ((d.log g.grows).const_mul t.u)
    rw [mul_one,zero_add] at z
    apply z.congr
    intro i
    simp only [same, Nat.card_eq_fintype_card, Fintype.card_unit, Nat.cast_one, mul_one, k, y,
      sub_div, mul_div_assoc, sub_add_cancel]
    rfl
  have shows : (y.window J).Shows ((x.onBand (pocket K)).deeper default) := by
    rw [← pane_fullIn, fullIn_default]
    exact hx.full.window_shows (B.deepIn_radial default (fun i => (pocket K i).all Unit))
  rw [← B.belowIn_eq default, B.belowIn_real, ← Obj.length_deeper, ← shows.length_eq,
    Raw.length, Scale.eval_tendsto_iff]
  refine conv.congr (fun i => ?_)
  change _ / Real.log (K.height i.1) = B.weight i.1 * _
  rw [tr.weight, div_eq_mul_inv, mul_comm]

lemma real_residue (tr : B.Trace K) (s : AsymptoticMeasurements B.U K.height m)
    (h : a.PhaseSeeds K m) (ht : 0 < t.width)
    (J : Ω → Region) (b : B.Box J (-1) 0) : (B.M t).Resolved (a.R t) J := by
  have z : a.ActivatedSeed K := ⟨tr,m,s,h⟩
  have w := pocket_box tr
  have u := slot_length tr s (red_shows z ht) (lamp_audible s h ht).1
  have e : (a.R t).gain (pocket K) = algebraMap ℝ _ t.width := by
    rw [gain_eq,u,B.mass_all,w.coordHi,w.coordLo]
    simp [Therm.width]
  have eq : (a.R t).gain J = (a.R t).gain (pocket K) := by
    have lo := b.coordLo.trans w.coordLo.symm
    have hi := b.coordHi.trans w.coordHi.symm
    exact le_antisymm ((a.R t).gain_le lo.ge hi.le) ((a.R t).gain_le lo.le hi.ge)
  have p : (B.M t).Profile 0 := (B.step_m t).profile (by
    apply tendsto_const_nhds.congr
    intro i
    simp)
  rw [resolved_gain,(corners z ht).1.length,eq,e,profile_gain p b]
  norm_num

end AbsoluteHodge.Bridge.PP
