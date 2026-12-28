module
public import Bridge.K1Measured

/-! The profile bounds for a prescribed packet assignment hold on a
filter-large set of indices that may depend on the assignment. For each
request select such a domain along with the numerical constants. Buy tickets
for conditional comparisons. After choosing the common assignment, intersect
the domain for the one requested accuracy with the tests of that precision. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1.Post
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds Filter Topology
universe v

structure Scope {ι : Type} (u : Ultrafilter ι) (M : Type*) where
  good : ι → M → Prop
  often (m : M) : ∀ᶠ i in u, good i m

def Scope.within {ι : Type} {u : Ultrafilter ι} {M X : Type*} (q : Scope u M)
    (sees : M → X → Prop) (i : ι) : M → X → Prop := fun m x => sees m x ∧ q.good i m

section
variable [Digit] {ι I : Type} {V : Chapel} {u : Ultrafilter ι}
    {a : ι → Hour V I} {C : ι → Type v}
    (b : Purchase C) (k : LogScale u) (t : Therm)
    (sees : (∀ i, C i) → EvaluationWindow a → Prop)

def LocalEstimate (α : ℝ) : Prop :=
  ∀ f : Format, f.Valid α → ∀ H δ : ℝ, 0 < H → 0 < δ →
  ∃ (ε : ℝ) (q : Scope u (∀ i, C i)), 0 < ε ∧ ∀ r : ℝ, 0 < r → ∀ᶠ i in (u : Filter ι),
    ∀ d : Desc a i, d.Fits f (k.height i) →
      b.can i (r / Real.log (k.height i)) (Test k t (q.within sees i) f H δ ε i d)

theorem edged [Arena.Facts] {α : ℝ} (big : ∀ i, 2 ≤ k.height i)
    (ht : 0 ≤ t.width)
    (quiet : ∀ m x, sees m x → ∀ (d : ∀ i, Desc a i) (r : ℝ),
      PP.Quiet u t.width k.height d (x.sings t k.height r))
    (localEstimate : LocalEstimate b k t sees α) : Edged k t α sees := by
  intro D _ s valid
  have bpos (n) : 0 < bound n := by unfold bound; positivity
  choose ε q he hc using fun (x : D × ℕ) =>
    localEstimate (s x.1).fmt (valid x.1).fmt (bound x.2) (1 / bound x.2)
      (bpos x.2) (one_div_pos.mpr (bpos x.2))
  let R := fun (x : D × ℕ) (i : ι) => Checks k t ((q x).within sees i) (s x.1) x.2 (ε x) i
  have cheap (x) (r : ℝ) (hr : 0 < r) : ∀ᶠ i in (u : Filter ι), b.can i r (R x i) := by
    filter_upwards [hc x r hr] with i hi
    have hlog : 0 < Real.log (k.height i) := Real.log_pos (by linarith [big i])
    apply b.weaken (b.combine (P := fun j : Fin (tally k.height (s x.1) i) =>
      Test k t ((q x).within sees i) (s x.1).fmt (bound x.2) (1 / bound x.2) (ε x) i ((s x.1).row j.val i))
        (fun j => hi _ (tally_fits _ _ _ j.val j.isLt)))
    rw [Fintype.card_fin,← mul_div_assoc,div_le_iff₀ hlog,mul_comm r]
    exact mul_le_mul_of_nonneg_right
      (le_trans (Nat.cast_le.mpr (tally_le _ _ _)) (Nat.floor_le hlog.le)) hr.le
  obtain ⟨m,hm⟩ := choose_countable b (tendsto_nat_floor_atTop.comp k.log.grows) R cheap
  refine ⟨m,?_⟩
  intro z x y hx hy d hd H H' _ _ Y Z hY hZ
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max H H') r⁻¹)
  have hmax : max (max H H') r⁻¹ < bound n := hn.trans (by unfold bound; linarith)
  obtain ⟨h,hrn⟩ := max_lt_iff.mp hmax
  have lt : 1 / bound n < r := by
    rw [one_div]
    exact (inv_lt_comm₀ (bpos n) hr).mpr hrn
  have h₁ := (max_lt_iff.mp h).1
  have h₂ := (max_lt_iff.mp h).2
  have hk : ∀ᶠ i in (u : Filter ι), 1 < k.height i :=
    Eventually.of_forall fun i => one_lt_two.trans_le (big i)
  have fit : ∀ᶠ i in (u : Filter ι), (d i).Fits (s z).fmt (k.height i) := by
    filter_upwards [hd] with i hi
    obtain ⟨j,hj,eq⟩ := hi
    rw [eq]
    exact tally_fits _ _ _ _ hj
  have cy := PP.center_small hk ht fit hY (quiet m x hx _ _) (he (z,n))
  have cz := PP.center_small hk ht fit hZ (quiet m y hy _ _) (he (z,n))
  filter_upwards [hm (z,n),hd,hY _ (he (z,n)),hZ _ (he (z,n)),cy,cz,(q (z,n)).often m] with i hi hdi hY hZ sy sz ok
  obtain ⟨j,hj,eq⟩ := hdi
  have Htest : Test k t ((q (z,n)).within sees i) (s z).fmt (bound n) (1 / bound n) (ε (z,n)) i (d i) (m i) := by
    rw [eq]
    exact hi ⟨j,hj⟩
  have kn : 0 ≤ k.height i := by linarith [big i]
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (Htest m rfl x y ⟨hx,ok⟩ ⟨hy,ok⟩ _ _
    (hY.weaken (mul_le_mul_of_nonneg_right h₁.le kn) le_rfl (Set.Subset.refl _))
    (hZ.weaken (mul_le_mul_of_nonneg_right h₂.le kn) le_rfl (Set.Subset.refl _)) sy.2 sz.2) lt

open LimitLength

def RayEstimate (α : ℝ) : Prop :=
  ∀ f : Format, f.Valid α → ∀ H : ℝ, 0 < H →
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
  ∃ (ε L : ℝ) (q : Scope u (∀ i, C i)), 0 < ε ∧ 0 < L ∧ ∀ᶠ i in (u : Filter ι),
    ∀ d : Desc a i, d.Fits f (k.height i) → ∀ p : Probe d.Y,
      b.can i (L * k.height i ^ (1 + α - 2 * f.βlo)) (Ray k t (q.within sees i) f H δ ε n i d p)

theorem of_probes [Arena.Facts] {α : ℝ} (h : RayEstimate b k t sees α) :
    LocalEstimate b k t sees α := by
  intro f valid H δ hH hδ
  let A := Claims.of_prerequisites
  obtain ⟨n,⟨ρ,hρ,modulus⟩,ray⟩ :=
    ((A.modulus t.width ((f.N:ℝ)*f.N) hδ).and (h f valid H hH)).exists
  obtain ⟨ε,L,q,hε,hL,cheap⟩ := ray ρ hρ
  refine ⟨min ε ρ,q,lt_min hε hρ,fun r hr => ?_⟩
  have neg : 1 + α - 2 * f.βlo < 0 := sub_neg.mpr valid.gap
  filter_upwards [cheap,power_saving k neg L hr,k.grows.eventually (eventually_gt_atTop 1)]
    with i hcan hs hk
  intro d hd
  let e := Classical.choice (A.finer d.measure)
  let P : Bool → Probe d.Y := fun z => if z then PP.fine e else PP.coarse d.measure
  have useBoth := b.combine (P := fun z : Bool => Ray k t (q.within sees i) f H ρ ε n i d (P z))
    (fun z => hcan d hd (P z))
  rw [Fintype.card_bool,Nat.cast_ofNat] at useBoth
  apply b.mono (b.weaken useBoth hs)
  intro c hc m hi x y hx hy Y Z hY hZ smallY smallZ
  have lg := Real.log_pos hk
  have small := mul_le_mul_of_nonneg_right (min_le_right ε ρ) lg.le
  have compare (z : Bool) : |probe (P z).e (Y 0) n - probe (P z).e (Z 0) n| ≤
      ρ * √(Real.log (k.height i)) := by
    have m1 := hc z m hi x y hx hy Y Z
      (hY.weaken le_rfl (min_le_left _ _) (Set.Subset.refl _))
      (hZ.weaken le_rfl (min_le_left _ _) (Set.Subset.refl _))
    rw [Probe.sought,Probe.sought,← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (Real.sqrt_pos.mpr lg)] at m1
    exact m1
  have width := d.plate.pat.width_le.trans (hd.src.width_le hk.le)
  have hcst := modulus d.measure e lg width (hY.caps _ (specDom_zero _))
    (hZ.caps _ (specDom_zero _)) (smallY.trans small) (smallZ.trans small)
    (compare true) (compare false)
  rw [Diagram.cost,Diagram.cost,← sub_div,abs_div,abs_of_pos lg,div_le_iff₀ lg]
  exact hcst

end

section
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel ShiftedLattice MovingFlags VolumeComparison PriceSelection
open scoped OAI.Analysis.Harmonic

variable [FieldComparison.CentroidCosts] [InterpolationSystem]
    {I ι : Type} {U : Ultrafilter ℕ}

variable [Digit] {V : Chapel} {a : ι → Hour V I} {u : Ultrafilter ι}
    (k : LogScale u) (t : Therm) (sees : Choices a U → EvaluationWindow a → Prop)

def Preparation (α : ℝ) : Prop :=
  ∀ f : Format, f.Valid α → ∀ H : ℝ, 0 < H →
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
  ∃ (N : ℕ) (L ε B : ℝ) (q : Scope u (Choices a U)), 1 ≤ L ∧ 0 < ε ∧ 0 < B ∧
    ∀ᶠ i in (u : Filter ι), ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ p : Probe d.Y, Prepared k t (q.within sees i) α f H L δ ε B N n i d p

variable [JointSelection] [RationalTests.Stock] [Finite I] [ArrayRecovery]

set_option maxHeartbeats 950000 in
theorem probes_of_jobs (free : U.toFilter ≤ atTop) {α : ℝ} (h : Preparation k t sees α) :
    RayEstimate (tickets a free) k t sees α := by
  classical
  intro f valid H hH
  filter_upwards [h f valid H hH] with n prep
  intro δ hδ
  have small : 0 < δ / 100 := by positivity
  obtain ⟨N,L,ε,B,q,hL,hε,hB,prepared⟩ := prep _ small
  obtain ⟨T,hT,pay⟩ := ArrayRecovery.estimate N H L f.βhi _ hH hL valid.hi small
  refine ⟨ε,T*B,q,hε,mul_pos hT hB,?_⟩
  filter_upwards [prepared,k.grows pay,k.grows.eventually (eventually_ge_atTop 1)]
    with i hi issue big
  intro d hd p
  obtain ⟨s,realize⟩ := hi d hd p
  let cost := T * B * k.height i ^ (1 + α - 2 * f.βlo)
  change Permit cost _
  refine ⟨s,fun F hF P hu => ?_⟩
  obtain ⟨j,setup,view⟩ := realize F hF P hu
  let D := F.pd P U hu
  let good (z : ℕ) := (j z).S true = k.height i ^ d.β ∧
    ∃ X : ℝ, X ≤ B * (a i).leaf.δ * k.height i ^ α / k.height i ^ d.β ∧
      (j z).Setup (k.height i) z N X
  have emit (z : ℕ) : ∃ v : Ticket D Spin,
      v.Printed (hue Bool) cost ∧
      (good z → (j z).Tight v (k.height i) z N H L (δ/100)) := by
    by_cases ok : good z
    · obtain ⟨hs,X,hX,cert⟩ := ok
      obtain ⟨v,pr,ht⟩ := issue D (j z) z d.β X hs hd.β.2 cert
      refine ⟨v,pr.weaken ?_,fun _ => ht⟩
      rw [hs]
      exact ticket_bound hT hB big (a i).leaf.pos hd.β.1 hX
    · exact ⟨⊤,Ticket.Printed.top.weaken (by unfold cost; positivity),fun h => (ok h).elim⟩
  choose v pr tight using emit
  refine ⟨v,pr,?_⟩
  intro book pick c paid m hm x y hx hy Y Z hY hZ
  have X := view book pick m hm x hx Y hY
  have Z' := view book pick m hm y hy Z hZ
  obtain ⟨z,hv,hg,⟨r,F₁,m₁,w₁,d₁⟩,s,F₂,m₂,w₂,d₂⟩ :=
    (paid.and_eventually (setup.and (X.and Z'))).exists
  have near := tight z hg _ _
    ⟨F₁,c.draw r,m₁,hv r,w₁,d₁⟩ ⟨F₂,c.draw s,m₂,hv s,w₂,d₂⟩
  exact near.trans (by linarith)

end

section
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation

variable [Digit] [OriginalSpaceLaws] [Arena.Facts] [FieldComparison.CentroidCosts]
    {I ι : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ι → Hour V I}
    {u : Ultrafilter ι} (k : LogScale u) (t : Therm)
    (sees : Choices a U → EvaluationWindow a → Prop)

/-- Uniformity is only required for the cost and the disk losses. The
gate circuit can depend on the diagram, slot assignment and probe. -/
def Circuits (α : ℝ) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α → ∀ H : ℝ, 0 < H →
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
  ∃ᶠ J : ℝ in atTop, ∃ A : ℝ, ∀ (v : Invoice V.RankI f.N) s room
    (w : Issued v t.width J A δ s room),
  ∃ᶠ N : ℕ in atTop, ∃ (L B : ℝ) (q : Scope u (Choices a U)), 1 ≤ L ∧ 0 < B ∧
    ∀ᶠ i in (u : Filter ι), ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
    ∀ p : Probe d.Y, Encoded (k := k) (plan := plan) (d := d) w p N n α B L H (q.within sees i)

set_option maxHeartbeats 950000 in
theorem preparation_of_circuits [ResidueTerms.Claims] {α : ℝ} (h : Circuits k t sees α) :
    Preparation k t sees α := by
  intro f valid H hH
  filter_upwards [h f valid H hH] with n orders
  intro δ hd
  obtain ⟨J,⟨A,produce⟩,hj,hv⟩ :=
    ((orders δ hd).and_eventually ((eventually_ge_atTop 0).and
      (issue V.RankI f.N t.width_nonneg hd))).exists
  obtain ⟨v,s,room,w⟩ := hv A
  obtain ⟨N,⟨L,B,q,hL,hB,localData⟩,reserve⟩ :=
    ((produce v s room w).and_eventually (eventually_large v.recipe J n v.budget)).exists
  refine ⟨N,L,δ/16,B,q,hL,by positivity,hB,?_⟩
  filter_upwards [localData, k.grows (inner_eventually valid.hi hH),
    k.grows (eventually_ge_atTop 1)] with i hi inner big
  intro d fits p
  obtain ⟨plan,hp⟩ := available (fun j => (a i).nonempty_grip j 0) d.plate f.N (k.height i)
  have ready := (hp big).2 fits.src
  exact prepared_of_circuit w hd hj t.width_nonneg ready (inner d.β fits.β.2)
    reserve (hi d fits plan ready p)

end

section
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds FourierGates Filter Topology
open Schanuel.ShiftedLattice Schanuel.Presentation Schanuel.MovingFlags VolumeComparison PriceSelection
open HodgeBounds.DiagramBounds Seating Arena SeedCompilation
open OAI.Analysis.Harmonic MeasureTheory
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] [Arena.Facts] [FieldComparison.CentroidCosts]

variable {I ι : Type} {U : Ultrafilter ℕ} {V : Chapel} {a : ι → Hour V I}
    {u : Ultrafilter ι} {k : LogScale u} {t : Therm}
    {sees : Choices a U → EvaluationWindow a → Prop}
    {α H L δ B τ : ℝ} {N n : ℕ} {f : HodgeBounds.Format}
    {i : ι} {d : Desc a i} {p : Probe d.Y}
    {plan : Plan (a i).SectorChart f.N} {v : Invoice V.RankI f.N}
    {s : SeedCompilation.Stage} {room : SeedCompilation.Room} {A J : ℝ}

def Measured (k : LogScale u) (t : Therm)
    (sees : Choices a U → EvaluationWindow a → Prop) (α : ℝ) : Prop :=
  ∀ f : HodgeBounds.Format, f.Valid α → ∀ H : ℝ, 0 < H →
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
  ∃ᶠ J : ℝ in atTop, ∃ A : ℝ, ∀ (v : Invoice V.RankI f.N) s room
    (w : Issued v t.width J A δ s room),
  ∀ τ : ℝ, 0 < τ →
  ∃ᶠ N : ℕ in atTop, ∃ (B : ℝ) (q : Scope u (Choices a U)), 0 < B ∧
    ∀ᶠ i in (u : Filter ι), ∀ d : Desc a i, d.Fits f (k.height i) →
    ∀ plan : Plan (a i).SectorChart f.N, Ready (k.height i) d.plate plan →
    ∀ p : Probe d.Y, GateData (k := k) (plan := plan) (d := d) w p N n α B τ H (q.within sees i)

theorem circuits_of_measurements (clip : Visor.Uniform) (h : Measured k t sees α) :
    Circuits k t sees α := by
  intro f valid H hH
  filter_upwards [h f valid H hH] with n outer
  intro δ hd
  refine ((outer δ hd).and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro J ⟨⟨A,orders⟩,hj⟩
  refine ⟨A,?_⟩
  intro v s room w
  have he : 0 < δ/4 := by positivity
  obtain ⟨L,hL,pad⟩ := protects clip w.sign t.width_nonneg hj he
  obtain ⟨τ,hτ,tiny⟩ := tiny_tip (s.factor * Fintype.card (V.J × Fin f.N)) he
  refine ((orders v s room w τ hτ).and_eventually (eventually_large v.recipe J n v.budget)).mono ?_
  rintro N ⟨⟨B,q,hB,store⟩,reserve⟩
  refine ⟨L,B,q,hL,hB,?_⟩
  filter_upwards [store] with i hi
  intro d hd plan ready p
  exact encoded_of_data w ready pad hτ.le tiny reserve (hi d hd plan ready p)

end

end AbsoluteHodge.Bridge.K1.Post
