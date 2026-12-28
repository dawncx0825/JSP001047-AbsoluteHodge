module
public import Bridge.K1Shears
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.EdgeInterpolation
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.SignDiamond

/-!
The proof follows OpenAI/math, PeriodBounds/HodgeGrids/Proof,
SignDiamond, BoundaryComparison and EdgeInterpolation. The changes
replace each use of the full_direct by bounded elementary shears
or the disk law, so the sign comparison applies to the given batch.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates OAI.NumberTheory.Transcendence.Schanuel.CAT

variable [Digit]
variable [FullBandLaws] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
variable {a b : ComplexBand B t Unit} {x y : ComplexBandFamily B t Unit} {s : Bool}

namespace Grid

open Matrix

lemma at_zero_direct (h : a.Maxwell) (le : a ≤ b) :
    a.graph b 0 = (b.twins a).wire (fun _ => frame) := by
  let p := b.twins a
  let e := Equiv.swap false true
  let w := Vec.twoByTwo 0 1 1 0
  have hw : ∀ᶠ _ in (B.U : Filter α), IsUnit w :=
    .of_forall fun _ => by simp [w, Matrix.isUnit_iff_isUnit_det, Vec.two_det]
  have perm : p.wire (fun _ => w) = p.creindex e := by
    apply (p.shows.wire hw).eq_of_eventuallyEq (p.shows.creindex e)
    exact .of_forall fun _ => (show w = (1 : Matrix Bool Bool ℂ).submatrix (Equiv.symm e) id
      by ext (_|_) (_|_) : 2 <;> rfl) ▸ StateSpace.wire_perm e _
  have swap : p.wire (fun _ => w) = a.twins b := by
    rw [perm]; unfold p FullBand.twins
    rw [FullBand.creindex_cfamily]
    exact congrArg _ (funext (by rintro (_|_) <;> rfl))
  have change : (fun _ : α => frame) = (fun _ => lower 1) * (fun _ => w) := by
    ext : 1
    simp [w, Vec.lower_two, Vec.two_mul, frame_two]
  rw [change, FullBand.wire_mul (uses_lower _) hw, swap, fixed_lower_direct h le]
  simp [FullBand.graph, Vec.upper_zero]
  exact FullBand.wire_one _

lemma at_one_direct (h : a.Maxwell) (le : a ≤ b) :
    a.graph b 1 = (a.twins b).wire (fun _ => frame) := by
  let d := diagonal (pick (-1:ℂ) 1)
  have dd : d = Vec.twoByTwo (-1) 0 0 1 := by ext (_|_) (_|_) : 2 <;> rfl
  have du : ∀ᶠ _ in (B.U : Filter α), IsUnit d :=
    .of_forall fun _ => by simp [dd, Matrix.isUnit_iff_isUnit_det, Vec.two_det]
  have change : (fun _ : α => frame) =
      (fun _ => upper 1) * ((fun _ => lower (-1)) * (fun _ => d)) := by
    ext : 1
    simp [dd, Vec.lower_two, Vec.upper_two, Vec.two_mul, frame_two]
  have minus : (a.twins b).wire (fun _ => d) = a.twins b := by
    rw [FullBand.twins, FullBand.wire_diagonal_cfamily _ (.of_forall fun _ => by
      rintro (_|_) <;> simp [pick])]
    congr 1
    funext i; cases i
    · simp only [pick, Bool.false_eq_true, ↓reduceIte]
      rw [h.wire_scalar _ (.of_forall fun _ => by simp)]
      simp; exact FullBand.dial_zero _
    · simp [pick]; exact FullBand.wire_one _
  rw [change, FullBand.wire_mul (uses_upper (fun _ => 1)) ?_, FullBand.wire_mul (uses_lower _) du,
    minus, fixed_lower_direct h le]
  · rfl
  · exact ((uses_lower _).and du).mono fun _ q => q.1.mul q.2

end Grid
namespace Grid.Coincidence

variable {J : α → Region}

namespace Ray

variable (h : Ray s a b)
include h

lemma within_direct {p} (hp : Bounded B.U p) :
    curve s a b p ∈ Set.Icc ((cold s a b).twins (cold s a b)) ((hot s a b).twins (hot s a b)) := by
  rw [← fixed_direct h.coldness hp, ← fixed_direct h.hotness hp]
  exact ⟨(FullBand.wire_le_wire (uses_upper p)).mpr (FullBand.twins_mono le_rfl h.edge.1),
    (FullBand.wire_le_wire (uses_upper p)).mpr (FullBand.twins_mono h.edge.1 le_rfl)⟩

lemma first_direct :
    curve s a b 0 = ((hot s a b).twins (cold s a b)).wire (fun _ => frame) :=
  at_zero_direct h.coldness h.edge.1

lemma second_direct :
    curve s a b 1 = ((cold s a b).twins (hot s a b)).wire (fun _ => frame) :=
  at_one_direct h.coldness h.edge.1

variable {c : ComplexBand B t Unit}

lemma center_direct (pr : Prices) (g : Ray s a c) :
    (curve s a b 0).sq (curve s a c 1) = a.sq b + a.sq c := by
  rw [h.first_direct, g.second_direct, FullBand.sq_wire (.of_forall fun _ => pr.basis.unit),
    FullBand.sq_twins]
  rw [FullBand.sq_comm a b]
  cases s
  · exact add_comm _ _
  · rfl

lemma restricted_direct (pr : Prices) (g : Ray s a c)
    (r : a.Resolved b J) (q : a.Resolved c J) :
    ((curve s a b 0).onBand J).sq ((curve s a c 1).onBand J) = a.sq b + a.sq c := by
  rw [h.first_direct, g.second_direct, frame_onBand pr, FullBand.onBand_sq_twins,
    ← h.sq r, ← g.sq q, Obj.sq_comm (a.onBand J) (b.onBand J)]
  cases s
  · exact add_comm _ _
  · rfl

end Ray
end Grid.Coincidence

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence

open Matrix Filter Topology LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable [Digit]

variable {α : Type} {B : Batch α} {t : Therm} {K : LogScale B.U}
  {x y z : ComplexBandFamily B t Unit}

variable [FullBandLaws] [B.VanishingBatch]
variable {P : PairGauge} {r : GridRateBounds}

variable {a b c : ComplexBand B t Unit} {s : Bool}

lemma Ray.cross_direct (ray : Ray s a b)
    {f} (hf : Bounded B.U f) :
    (a.twins a).sq (curve s a b f) = a.sq b := by
  rw [← fixed_direct ray.source hf]
  unfold curve FullBand.graph
  rw [FullBand.sq_wire (uses_upper f), FullBand.sq_twins]
  cases s
  · change a.sq b + a.sq a = _
    rw [FullBand.sq_self, add_zero]
  · change a.sq a + a.sq b = _
    rw [FullBand.sq_self, zero_add]

lemma bad_direct (ba : Ray s a b) (ca : Ray s a c)
    {f g} (hf : Bounded B.U f) (hg : Bounded B.U g) :
    rooted ((curve s a b f).sq (curve s a c g)) ≤ rooted (a.sq b) + rooted (a.sq c) := by
  rw [← ba.cross_direct hf, ← ca.cross_direct hg, FullBand.sq_comm (a.twins a) (curve s a b f)]
  exact full_triangle _ _ _

lemma survey_direct
    (ba : Ray s a b) (ca : Ray s a c)
    (lb : Unclear s a b K) (lc : Unclear s a c K) :
    Survey s K a b c where
  first := ba.first_direct
  second := ca.second_direct
  center := ba.center_direct prices ca
  restricted := ba.restricted_direct prices ca
  fixed := fun h => fixed_direct ba.source h
  bad := bad_direct ba ca
  good {f g h} hb hc := by
    rw [← common a b c s h]
    refine le_antisymm (congr_full (lb hb) (lc hc)) (congr_full ?_ ?_)
    · rw [FullBand.sq_comm]; exact lb hb
    · rw [FullBand.sq_comm]; exact lc hc
  smith hb hc safe J :=
    (congr_band ((contract _ _ J).trans (lb hb)) ((contract _ _ J).trans (lc hc))).trans
      (rooted_mono ⟨_,rfl⟩ ⟨_,rfl⟩ (common_band a b c s safe J))

theorem findings_direct (ac : Across P B t r) (K : LogScale B.U) :
    Findings B t K where
  shows := BandFamily.Shows.graph
  pair := BandFamily.Shows.asPair
  edge _ _ := edge
  numerical hx hy hz tri s := by
    obtain ⟨l,h⟩ := trine_still ac hx hy hz tri s
    exact ⟨l, h, fun xy xz => survey_direct
      ⟨hx.obj_maxwell,hy.obj_maxwell,xy⟩ ⟨hx.obj_maxwell,hz.obj_maxwell,xz⟩
      (l.unclear hx.shows hy.shows) (h.unclear hx.shows hz.shows)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence

open Filter Metric LimitStates OAI.NumberTheory.Transcendence.Schanuel.CAT
variable {α : Type}

namespace Vane

variable {positive : Bool} {v : α → ℂ}

variable [Digit] [FullBandLaws] {B : Batch α} [B.VanishingBatch] {t : Therm}

open FullBand.CalibrationTest

variable (p : Vane positive v) (x y : ComplexBandFamily B t Unit)
variable {a b : ComplexBand B t Unit} {x y}
open scoped Alphabet
variable {s : Bool} {J : α → Region}
lemma center_direct (ray : Ray s a b)
    (sgn : (cold s a b).Signed positive (hot s a b)) (r : a.Resolved b J)
    (hx : x.Shows (cold s a b)) (hy : y.Shows (hot s a b)) :
    let u := p.loop x y
    ∃ mean : ComplexBand B t Bool,
      BandFamily.Shows (fun i => wCenter (u i)) mean ∧
      Raw.Shows (fun i => wCenter (onRibbon (u i) (region J i))) (mean.onBand J) ∧
      ((curve s a b v).onBand J).sq (mean.onBand J) = 0 := by
  have := FullBand.DiskLaw.holds
  refine ⟨((disk B t _).center (p.sea x y)).obj, ?_, ?_, ?_⟩
  · rw [← disk_center (p.loop x y)]
    exact ((FullBand.diskWorks B t _).live (p.good hx hy)).shows
  · rw [← disk_listenOn (p.loop x y)]
    apply (FullBand.diskWorks B t _).listenOn (p.good hx hy) _ (retained (Ray.align r s))
    intro ζ
    rw [(p.sample_sea hx hy ζ).eq]
    exact ray.within_direct (p.bounded _ _)
  · exact le_antisymm ((FullBand.onBand_sq_le ..).trans_eq (p.interp hx hy sgn))
      (Obj.sq_ge_zero ..)

lemma Centered_direct (ray : Ray s a b)
    (sgn : (cold s a b).Signed positive (hot s a b)) (r : a.Resolved b J) :
    ∃ (u : Tests B J) (mean : Obj B (Zone J)),
      Raw.Shows (fun i => wCenter (u i)) mean ∧
      rooted (((curve s a b v).onBand J).sq mean) ≤ 0 ∧
      ∀ ζ, Raw.Shows (fun i => u i (ζ i)) ((curve s a b (p.sample ζ)).onBand J) := by
  let x := cold s a b
  let y := hot s a b
  obtain ⟨mean,-,h,e⟩ := p.center_direct ray sgn r x.shows y.shows
  refine ⟨fun i => onRibbon (p.loop x.rep y.rep i) (region J i), mean.onBand J, h, ?_,
    fun ζ => (p.sample_sea x.shows y.shows ζ).restrict _⟩
  rw [e, rooted_zero]

end Vane
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open OAI.Analysis.Harmonic
open MeasureTheory
open scoped OAI.NumberTheory.Transcendence.Schanuel

variable [Digit] [FullBandLaws] {B : Batch α} [B.VanishingBatch] {t : Therm}
open Vane
open scoped Alphabet
variable {J : α → Region}
variable {a b c : ComplexBand B t Unit} {s : Bool} {K : LogScale B.U}
lemma Wedge.compare_direct (strait : ThetaGates.CoincidenceEstimates)
    (h : Wedge s K a b c) (rb : a.Resolved b J) (rc : a.Resolved c J)
    {D ε : ℝ} (hD : 0 ≤ D) (bd : rooted (a.sq b) + rooted (a.sq c) ≤ algebraMap ℝ _ D)
    (hε : 0 < ε) :
    rooted (a.sq b + a.sq c) - algebraMap ℝ _ (ε * D) ≤
      rooted ((b.onBand (enlarged K J)).sq (c.onBand (enlarged K J))) := by
  obtain ⟨p,q,bad,cost,hit⟩ := pair strait K hε
  obtain ⟨u,x,hx,dx,sx⟩ := p.Centered_direct h.ray h.left rb
  obtain ⟨v,y,hy,dy,sy⟩ := q.Centered_direct h.toe h.right rc
  rw [← h.survey.restricted rb rc]
  apply (sub_le_sub_right (congr_band dx dy) _).trans
  obtain ⟨ζ,w⟩ := witness hD cost hx hy
  rw [(sx ζ).sq_eq (sy ζ)] at w
  by_cases bads : ∀ᶠ i in B.U, ζ i ∈ bad i
  · apply (w.2 bads).trans
    apply le_trans _ (trim_nonneg (.of_forall fun i => Real.sqrt_nonneg _))
    exact sub_nonpos.mpr ((contract ..).trans ((h.survey.bad (p.bounded _ _) (q.bounded _ _)).trans bd))
  obtain ⟨_,hp,hq,safe⟩ := hit ζ (Ultrafilter.eventually_not.mpr bads)
  exact w.1.trans (h.survey.smith hp hq safe J)

open Topology in
lemma Wedge.restricted_direct (strait : ThetaGates.CoincidenceEstimates)
    (h : Wedge s K a b c) (rb : a.Resolved b J) (rc : a.Resolved c J) :
    a.sq b + a.sq c ≤ (b.onBand (enlarged K J)).sq (c.onBand (enlarged K J)) := by
  set d := (b.onBand (enlarged K J)).sq _
  have low : algebraMap ℝ _ 0 ≤ d := (map_zero _).trans_le (Obj.sq_ge_zero ..)
  have m : StrictMono (algebraMap ℝ (Ht B.U)) := algebraMap_strictMono _
  have hd : d = algebraMap ℝ _ d.toReal := trim_bounded low
    ((FullBand.onBand_sq_le ..).trans_eq (h.ray.pair.symm.trans h.toe.pair).lift_sq.symm)
  let D := √(a.sq b).toReal + √(a.sq c).toReal
  have bd : rooted (a.sq b) + rooted (a.sq c) ≤ algebraMap ℝ _ D := by
    rw [← h.ray.pair.lift_sq, ← h.toe.pair.lift_sq, rooted_real, rooted_real, ← map_add]
  rw [hd, ← h.ray.pair.lift_sq, ← h.toe.pair.lift_sq, ← map_add, m.le_iff_le,
    ← Real.sqrt_le_sqrt_iff (m.le_iff_le.mp (low.trans_eq hd))]
  have ti : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have err := ti.mul_const D
  rw [zero_mul] at err
  rw [← sub_zero (√(_ + _))]
  apply le_of_tendsto (tendsto_const_nhds.sub err)
  filter_upwards [self_mem_nhdsWithin] with ε pos
  rw [← m.le_iff_le, map_sub, ← rooted_real, ← rooted_real, map_add,
    h.ray.pair.lift_sq, h.toe.pair.lift_sq, ← hd]
  exact h.compare_direct strait rb rc (by positivity) bd pos

lemma Wedge.full_direct (strait : ThetaGates.CoincidenceEstimates)
    (h : Wedge s K a b c) :
    a.sq b + a.sq c ≤ b.sq c := by
  obtain ⟨J,r⟩ := FullBand.exists_resolved (a ⊓ (b ⊓ c)) (a ⊔ (b ⊔ c))
  have m : a ∈ Set.Icc (a ⊓ (b ⊓ c)) (a ⊔ (b ⊔ c)) := ⟨inf_le_left, le_sup_left⟩
  exact (h.restricted_direct strait
    (r.sub m ⟨inf_le_of_right_le inf_le_left, le_sup_of_le_right le_sup_left⟩)
    (r.sub m ⟨inf_le_of_right_le inf_le_right, le_sup_of_le_right le_sup_right⟩)).trans
      (FullBand.onBand_sq_le ..)

lemma Wedge.separates_direct (strait : ThetaGates.CoincidenceEstimates)
    (h : Wedge s K a b c)
    (e : a.sq b + a.sq c = algebraMap ℝ _ t.width * (b.D c + c.D b)) :
    Separates K a b c where
  sq := h.full_direct strait
  restriction rb rc :=
    let le := h.restricted_direct strait rb rc
    ⟨resolved (e.symm.trans_le le), le⟩

theorem signs_direct (strait : ThetaGates.CoincidenceEstimates)
    {P r} (across : Across P B t r) (K : LogScale B.U) : Signs P B K t where
  iff := BandFamily.Shows.signed
  diamond := across.diamond
  leaving {x y z} hx hy hz tri l r pos neg := by
    have a : LocalEdge true x.obj y.obj := ⟨l.le,l.finite⟩
    have b : LocalEdge true x.obj z.obj := ⟨r.le,r.finite⟩
    have w : Wedge true K x.obj y.obj z.obj := ⟨
      ((findings_direct across K).numerical hx hy hz tri true).2.2 a b,
      ⟨hx.obj_maxwell,hy.obj_maxwell,a⟩, ⟨hx.obj_maxwell,hz.obj_maxwell,b⟩, pos, neg⟩
    have e := overlap_out l r (w.full_direct strait)
    refine ⟨e, w.separates_direct strait ?_⟩
    rw [FullBand.D_via_inf, FullBand.D_via_inf z.obj, inf_comm z.obj, e, l.sq, r.sq, mul_add]
  entering {x y z} hx hy hz tri l r pos neg := by
    have a : LocalEdge false x.obj y.obj := ⟨l.le,l.finite⟩
    have b : LocalEdge false x.obj z.obj := ⟨r.le,r.finite⟩
    have w : Wedge false K x.obj y.obj z.obj := ⟨
      ((findings_direct across K).numerical hx hy hz tri false).2.2 a b,
      ⟨hx.obj_maxwell,hy.obj_maxwell,a⟩, ⟨hx.obj_maxwell,hz.obj_maxwell,b⟩, pos, neg⟩
    have e := overlap_in l r (w.full_direct strait)
    refine ⟨e, w.separates_direct strait ?_⟩
    rw [FullBand.sq_comm, FullBand.sq_comm x.obj, FullBand.D_via_sup, FullBand.D_via_sup z.obj, sup_comm z.obj,
      e, l.sq, r.sq, mul_add, add_comm]

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence
