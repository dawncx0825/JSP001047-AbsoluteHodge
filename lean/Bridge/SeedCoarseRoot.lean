module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.FineCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.AnalyticLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.GapTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootDerivatives
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Height
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.IteratedPeriods.ComparisonSheetHeight
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.RootBounds
import Mathlib.Analysis.Analytic.Polynomial
import OAI.Analysis.Nash.ClosestRoot
import OAI.Analysis.Nash.AlgebraicBranch
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative continuation on the coarse sheet following the sample on
page 22 of Monodromy and algebraic relations among periods. A contraction
using the fixed derivative at the sample controls the whole disk. The local
analytic argument uses the scalar implicit function theorem as in the
upstream Heights.FineCoordinates. -/

@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedCoarseRoot
open OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds
open Heights Filter Real MvPolynomial Arith Elim Dioph
open scoped Topology NNReal
open Metric

/-- A uniform Newton correction on a closed disk gives a unique zero in
its interior. The comparison derivative is fixed at the sampled point. -/
theorem contraction_root {f d : ℂ → ℂ} {z δ : ℂ} {r : ℝ}
    (hδ : δ ≠ 0) (hr : 0 < r)
    (hd : ∀ x, HasDerivAt f (d x) x)
    (hsmall : ‖f z‖ < r / 2 * ‖δ‖)
    (hclose : ∀ x ∈ closedBall z r, dist (d x) δ ≤ 1/2 * ‖δ‖) :
    ∃! x, x ∈ ball z r ∧ f x = 0 := by
  let F (x : ℂ) := x - f x / δ
  have hp : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
  have step : dist (F z) z < r/2 := by
    rw [dist_eq_norm,show F z - z = -(f z / δ) by unfold F;ring,norm_neg,norm_div]
    exact (div_lt_iff₀ hp).mpr hsmall
  have lip : LipschitzOnWith (1/2) F (closedBall z r) := by
    refine (convex_closedBall z r).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun x => 1 - d x / δ) (fun x _ =>
        ((hasDerivAt_id' x).sub ((hd x).div_const δ)).hasDerivWithinAt) ?_
    intro x hx
    apply NNReal.coe_le_coe.mp
    simp only [coe_nnnorm, NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [show 1 - d x / δ = (δ - d x) / δ by rw [sub_div,div_self hδ],norm_div,
      ← dist_eq_norm,dist_comm]
    exact (div_le_iff₀ hp).mpr (hclose x hx)
  have hz : z ∈ closedBall z r := mem_closedBall_self hr.le
  have maps (x : ℂ) (hx : x ∈ closedBall z r) : F x ∈ ball z r := by
    have hl := lip.dist_le_mul x hx z hz
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at hl
    rw [mem_ball]
    linarith [dist_triangle (F x) (F z) z,mem_closedBall.mp hx]
  have mh : Set.MapsTo F (closedBall z r) (closedBall z r) :=
    fun _ hx => ball_subset_closedBall (maps _ hx)
  have hf : ContractingWith (1/2) (mh.restrict F _ _) := by
    refine ⟨by norm_num,?_⟩
    exact fun x y => lip x.property y.property
  obtain ⟨x,hx,he,-⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete mh hf hz
    (edist_ne_top _ _)
  change F x = x at he
  have fixed (t) : F t = t ↔ f t = 0 := by
    unfold F; rw [sub_eq_self,div_eq_zero_iff]
    simp [hδ]
  refine ⟨x,⟨he ▸ maps x hx,(fixed x).mp he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have he' := (fixed y).mpr hy'
  have hh := lip.dist_le_mul y (ball_subset_closedBall hy) x hx
  rw [he',he] at hh
  simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at hh
  exact dist_le_zero.mp (by linarith)

variable {σ ι : Type} [Fintype σ] {idx : σ → ι}

def partialValue (P : MvPolynomial (Option σ) ℤ) (a : σ → ℂ) (z : ℂ) :=
  aeval (snoc a z) (pderiv none P)

omit [Fintype σ] in
private theorem has_partial (P : MvPolynomial (Option σ) ℤ) (a : σ → ℂ) (z : ℂ) :
    HasDerivAt (fun t => aeval (snoc a t) P) (partialValue P a z) z := by
  simp only [partialValue,← eval_atTuple,Arith.atTuple_pderiv_none]
  exact Polynomial.hasDerivAt _ _

/-- Uniform one-variable Newton hypotheses over a multidimensional disk.
Local holomorphic implicit functions agree by uniqueness on the fixed
fiber disk. The center only has to be an approximate root. -/
theorem analytic_root (P : MvPolynomial (Option σ) ℤ) {a : σ → ℂ} {z δ : ℂ} {r R : ℝ}
    (hδ : δ ≠ 0) (hr : 0 < r)
    (hsmall : ∀ A ∈ ball a R, ‖aeval (snoc A z) P‖ < r / 2 * ‖δ‖)
    (hclose : ∀ A ∈ ball a R, ∀ t ∈ closedBall z r,
      dist (partialValue P A t) δ ≤ 1/2 * ‖δ‖) :
    ∃ w : (σ → ℂ) → ℂ, AnalyticOnNhd ℂ w (ball a R) ∧
      ∀ A ∈ ball a R, w A ∈ ball z r ∧ aeval (snoc A (w A)) P = 0 ∧
        ∀ t ∈ ball z r, aeval (snoc A t) P = 0 → t = w A := by
  have aux (A) (hA : A ∈ ball a R) := contraction_root hδ hr (has_partial P A)
    (hsmall A hA) (hclose A hA)
  choose! w hw using fun A hA => (aux A hA).exists
  have uniq (A) (hA : A ∈ ball a R) (t) (ht : t ∈ ball z r)
      (he : aeval (snoc A t) P = 0) : t = w A :=
    (aux A hA).unique ⟨ht,he⟩ (hw A hA)
  refine ⟨w,?_,fun A hA => ⟨(hw A hA).1,(hw A hA).2,uniq A hA⟩⟩
  intro A hA
  let f (p : (σ → ℂ) × ℂ) := aeval (snoc p.1 p.2) P
  have an : AnalyticAt ℂ f (A,w A) := by
    apply AnalyticAt.aeval_mvPolynomial
    rintro (_|j)
    · exact analyticAt_snd
    · exact analyticAt_pi_iff.mp (show AnalyticAt ℂ Prod.fst (A,w A) from analyticAt_fst) j
  have ne : partialValue P A (w A) ≠ 0 := by
    intro e
    have hh := hclose A hA _ (ball_subset_closedBall (hw A hA).1)
    rw [e,dist_zero_left] at hh
    linarith [norm_pos_iff.mpr hδ]
  obtain ⟨ha,he,hf,-⟩ := OAI.Analysis.Nash.ClosestRoot.analytic_implicit_scalar
    (a := fun _ => w A) an continuousAt_const (hw A hA).2 (has_partial P A _) ne
  apply ha.congr
  have hb := ha.continuousAt.eventually ((isOpen_ball (x := z) (ε := r)).mem_nhds
    (by rw [he];exact (hw A hA).1))
  filter_upwards [isOpen_ball.mem_nhds hA,hf,hb] with B hB hroot hnear
  exact uniq B hB _ hnear hroot

private theorem exp_margin {u v R : ℝ} (h : u + 1 < v - R) :
    exp u < exp v / 2 * exp (-R) := by
  have h2 : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h' : exp u * 2 < exp v * exp (-R) := calc
    _ ≤ exp u * exp 1 := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    _ < _ := by rw [← exp_add,← exp_add,exp_lt_exp]; linarith
  linarith

open Schanuel.PolynomialGap (Fits)

/-- The cost of moving the parameter depends only on polynomial size,
a lower bound for the derivative at the sampled root, and the requested
accuracy. It does not require a gap for all polynomials on the disk. -/
theorem quantitative_root {P : MvPolynomial (Option σ) ℤ} {a : σ → ℂ} {z : ℂ}
    {q D R L K : ℝ} (hq : 10 ≤ q) (hqD : q ≤ D) (hd : 2*q^2 ≤ D)
    (hc : (Nat.card σ : ℝ) + 1 ≤ q) (ha : ‖a‖ ≤ q) (hz : ‖z‖ ≤ q)
    (hP : Fits q P) (hroot : aeval (snoc a z) P = 0)
    (hr : 0 ≤ R) (hder : exp (-R) ≤ ‖partialValue P a z‖)
    (hL : D^4 + R + 2 ≤ L) (hK : L + D^4 + R + 2 ≤ K) :
    ∃ w : (σ → ℂ) → ℂ, AnalyticOnNhd ℂ w (omega a K) ∧ w a = z ∧
      ∀ A ∈ omega a K, dist (w A) z < exp (-L) ∧ aeval (snoc A (w A)) P = 0 := by
  let δ := partialValue P a z
  have hδ : δ ≠ 0 := norm_pos_iff.mp ((exp_pos _).trans_le hder)
  have big := hq.trans hqD
  have bound : (Nat.card (Option σ) : ℝ) ≤ D := by
    simpa [Nat.card_eq_fintype_card] using hc.trans hqD
  have hn (i : Option σ) : ‖snoc a z i‖ ≤ D := by
    cases i
    · exact hz.trans hqD
    · exact (norm_le_pi_norm a _).trans (ha.trans hqD)
  have h0 : 0 ≤ D^4 := by positivity
  have hsmall (A) (hA : A ∈ omega a K) :
      ‖aeval (snoc A z) P‖ < exp (-L) / 2 * ‖δ‖ := by
    have he : dist (aeval (snoc A z) P) (aeval (snoc a z) P) ≤ exp (D^4-K) := by
      apply (wiggle big bound (by linarith : 0 ≤ K) hn _ (hP.inc hqD)).1
      rintro (_|j)
      · exact (dist_self _).trans_le (exp_pos _).le
      · exact (dist_le_pi_dist A a j).trans (mem_ball.mp hA).le
    rw [hroot,dist_zero_right] at he
    exact he.trans_lt ((exp_margin (by linarith : D^4-K+1 < -L-R)).trans_le
      (mul_le_mul_of_nonneg_left hder (by positivity)))
  have hclose (A) (hA : A ∈ omega a K) (t) (ht : t ∈ closedBall z (exp (-L))) :
      dist (partialValue P A t) δ ≤ 1/2 * ‖δ‖ := by
    have hdP := fits_jet none hP (by linarith) (k := 1) (by norm_num;linarith)
    rw [Function.iterate_one] at hdP
    have he : dist (partialValue P A t) δ ≤ exp (D^4-L) := by
      apply (wiggle big bound (by linarith : 0 ≤ L) hn _ (hdP.inc hd)).1
      rintro (_|j)
      · exact mem_closedBall.mp ht
      · exact ((dist_le_pi_dist A a j).trans (mem_ball.mp hA).le).trans
          (exp_le_exp.mpr (by linarith))
    have half := exp_margin (by linarith : D^4-L+1 < 0-R)
    rw [exp_zero] at half
    exact he.trans (half.le.trans (mul_le_mul_of_nonneg_left hder (by norm_num)))
  obtain ⟨w,hw,h⟩ := analytic_root P hδ (exp_pos _) hsmall hclose
  exact ⟨w, hw, ((h a (mem_ball_self (exp_pos _))).2.2 z (mem_ball_self (exp_pos _)) hroot).symm,
    fun A hA => ⟨mem_ball.mp (h A hA).1,(h A hA).2.1⟩⟩

/-- A single polynomial budget for all first partials and the product
of discriminants and leading coefficients. -/
def budget (q : ℝ) := q^8 + 2*q^2 + q

def loss (q D : ℝ) := q * (D * (q*q) + D + q*D)

/-- Product formula at the sampled point. Only a nonvanishing test at
this point is required, not any uniform polynomial gap on a disk. -/
theorem low_eval {P : MvPolynomial σ ℤ} {a : σ → ℂ} {q D : ℝ}
    (hq : 0 ≤ q) (hd : 0 ≤ D) (hc : (Nat.card σ : ℝ) ≤ q)
    (ha : Low q a) (hf : Fits D P) (hn : aeval a P ≠ 0) :
    exp (-loss q D) ≤ ‖aeval a P‖ := by
  obtain ⟨E,fd,hE,hm,hh⟩ := ha
  let u : σ → E := fun i => ⟨a i,hm i⟩
  let φ := IsScalarTower.toAlgHom ℤ E ℂ
  have hs : affineHeight u ≤ q*q := by
    refine (affineHeight_le_sum u).trans ?_
    calc
      _ ≤ ∑ _ : σ, q := Finset.sum_le_sum (fun i _ => by
        rw [← height_map φ];exact hh i)
      _ = Nat.card σ * q := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hq
  let v := aeval u P
  have he : φ v = aeval a P := DFunLike.congr_fun (MvPolynomial.comp_aeval u φ) P
  have hv : v ≠ 0 := fun h => hn (by rw [← he,h,map_zero])
  have hv' : height v ≤ D * (q*q) + D + q*D := by
    have hx := height_polys hd hd (fun _ : Unit => P) (fun _ => hf.deg) (fun _ => hf.coeff) u
    have hl : Real.log (1+D) ≤ D := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+D)]
    rw [affineHeight_const] at hx
    exact hx.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs hd) le_rfl)
      ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hc hd)))
  rw [← he]
  refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) (le_norm_map φ.toRingHom hv)
  exact mul_le_mul ((Nat.cast_le.mpr (minpoly.natDegree_le v)).trans hE) hv'
    (height_nonneg v) hq

omit [Fintype σ] in
private lemma low_comp {x : ι → ℂ} {q : ℝ} (hx : Low q x) (f : σ → ι) :
    Low q (x ∘ f) := by
  obtain ⟨E,fd,hE,hm,hh⟩ := hx
  exact ⟨E,fd,hE,fun i => hm _,fun i => hh _⟩

variable [Fintype ι]

/-- Polynomial in the bit-size bound, independent of which sample root
or geometric component was chosen. -/
def accuracy (q : ℝ) := (budget q)^4 + loss q (budget q) + 2

/-- Continue every sampled root over the same ball. Each selected root
passes through the sample. In particular a displacement of at most
exp(-2 accuracy) in the parameter ball costs at most exp(-accuracy)
in the full affine coordinates. -/
theorem coarse_coordinates {e : Equations idx} {x : ι → ℂ} {q : ℝ}
    (hq : 10 ≤ q) (hc : (Nat.card σ : ℝ) + 1 ≤ q) (hi : (Nat.card ι : ℝ) ≤ q)
    (he : e.Bounded q) (hx : Low q x) (hn : ‖x‖ ≤ q)
    (hs : e.Solves (x ∘ idx) x) :
    ∃ b : (σ → ℂ) → ι → ℂ, AnalyticOnNhd ℂ b (omega (x ∘ idx) (2 * accuracy q)) ∧
      b (x ∘ idx) = x ∧ ∀ A ∈ omega (x ∘ idx) (2 * accuracy q),
        e.Solves A (b A) ∧ ‖b A - x‖ ≤ exp (-accuracy q) := by
  let D := budget q
  let R := loss q D
  let L := accuracy q
  have hq0 : 0 ≤ q := by linarith
  have hd : 2*q^2 ≤ D := by unfold D budget; linarith [show 0 ≤ q^8 by positivity]
  have hqD : q ≤ D := by unfold D budget; linarith [show 0 ≤ q^8 by positivity,sq_nonneg q]
  have hd0 := hq0.trans hqD
  have hr : 0 ≤ R := by unfold R loss;positivity
  have hL : D^4 + R + 2 ≤ L := le_rfl
  have hK : L + D^4 + R + 2 ≤ 2 * L := by linarith
  have hc' : (Nat.card σ : ℝ) ≤ q := by linarith
  have ha : ‖x ∘ idx‖ ≤ q :=
    (pi_norm_le_iff_of_nonneg hq0).mpr fun j => (norm_le_pi_norm x (idx j)).trans hn
  have hgood (A) (hA : A ∈ omega (x ∘ idx) (2*L)) : e.Good A := by
    have hf : Fits D e.D := (he.size_D hq hc' hi).intMv.mono
      (by unfold D budget;linarith [sq_nonneg q]) (by unfold D budget;linarith [sq_nonneg q])
    have hb := low_eval hq0 hd0 hc' (low_comp hx idx) hf hs.good.ne_zero
    have h0 : 0 ≤ D^4 := by positivity
    have hwig := (wiggle (hq.trans hqD) (hc'.trans hqD) (by linarith : 0 ≤ 2*L)
      (fun i => ((norm_le_pi_norm (x ∘ idx) i).trans ha).trans hqD)
      (fun i => (dist_le_pi_dist A (x ∘ idx) i).trans (mem_ball.mp hA).le) hf).1
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [hz,dist_zero_left] at hwig
    have hgap : exp (D^4-2*L) < exp (-R) := exp_lt_exp.mpr (by linarith)
    exact hgap.not_ge (hb.trans hwig)
  have each (i : ι) : ∃ w : (σ → ℂ) → ℂ, AnalyticOnNhd ℂ w (omega (x ∘ idx) (2*L)) ∧
      w (x ∘ idx) = x i ∧ ∀ A ∈ omega (x ∘ idx) (2*L),
        dist (w A) (x i) < exp (-L) ∧ e.value i A (w A) = 0 := by
    have hf := fits_jet none (he i).intMv (by linarith) (k := 1) (by norm_num;linarith)
    rw [Function.iterate_one] at hf
    have hc'' : (Nat.card (Option σ) : ℝ) ≤ q := by simpa [Nat.card_eq_fintype_card] using hc
    have hl : Low q (snoc (x ∘ idx) (x i)) := by
      have eq : snoc (x ∘ idx) (x i) = x ∘ (fun j => Option.elim j i idx) := by
        funext j; cases j <;> rfl
      rw [eq]
      exact low_comp hx _
    have hd' := low_eval hq0 hd0 hc'' hl (hf.mono hd hd)
      (hs.good.ne_pderiv (hs.value i))
    exact quantitative_root hq hqD hd hc ha ((norm_le_pi_norm x i).trans hn)
      (he i).intMv (hs.value i) hr hd' hL hK
  choose w hw hcenter hroot using each
  refine ⟨fun A i => w i A,fun A hA => AnalyticAt.pi (f := w) (fun i => hw i A hA),
    funext hcenter,fun A hA => ⟨⟨hgood _ hA,fun i => (hroot i A hA).2⟩,?_⟩⟩
  rw [← dist_eq_norm]
  exact (dist_pi_le_iff (exp_pos _).le).mpr (fun i => (hroot i A hA).1.le)

/-- With the sample given on a specified component, the whole disk lifts
to that same component. At the center the lift is the original point
as an algebra homomorphism, not only in the displayed coordinates. -/
theorem coarse_sheet {e : Equations idx} (S : Skin ℂ e) (p : S.Z.A →ₐ[S.E] ℂ)
    {q : ℝ} (hq : 10 ≤ q) (hc : (Nat.card σ : ℝ) + 1 ≤ q) (hi : (Nat.card ι : ℝ) ≤ q)
    (he : e.Bounded q) (hx : Low q (p ∘ S.Z.b)) (hn : ‖p ∘ S.Z.b‖ ≤ q) :
    ∃ L : ArchSheet S (p ∘ S.Z.b) (2 * accuracy q) (exp (-accuracy q)),
      L.point ((p ∘ S.Z.b) ∘ idx) = p := by
  let x := p ∘ S.Z.b
  let U := omega (x ∘ idx) (2 * accuracy q)
  have hs : e.Solves (x ∘ idx) x := S.Z.solves.map p.toRingHom
  obtain ⟨b,hb,ha,h⟩ := coarse_coordinates hq hc hi he hx hn hs
  have hsol (t) (ht : t ∈ U) : e.Solves (b t ∘ idx) (b t) := by
    rw [(h t ht).1.coord]
    exact (h t ht).1
  have ho : IsOpen U := isOpen_ball
  have hc' : IsPreconnected U := (convex_ball _ _).isPreconnected
  have hm : x ∘ idx ∈ U := mem_ball_self (exp_pos _)
  obtain ⟨y,hy,hy'⟩ := S.Z.face.lift_analytic ho hc' hb hsol hm p ha.symm
  refine ⟨⟨y,hy',?_,?_⟩,?_⟩
  · intro A hA j
    change (y A ∘ S.Z.b) (idx j) = A j
    rw [hy A hA]
    exact congrFun (h A hA).1.coord j
  · intro A hA
    rw [hy A hA]
    exact (h A hA).2
  · exact S.Z.face.ext ((hy _ hm).trans ha)

theorem accuracy_little {s : Stage} {q : ℕ → ℝ} (h : s.Little q) :
    s.Little (fun i => accuracy (q i)) := by
  have c := s.little_const (2 : ℝ)
  have d : s.Little (fun i => budget (q i)) :=
    ((h.pow 8).add (c.mul (h.pow 2))).add h
  have r : s.Little (fun i => loss (q i) (budget (q i))) :=
    h.mul (((d.mul (h.mul h)).add d).add (h.mul d))
  exact ((d.pow 4).add r).add c

theorem log_radius_little {s : Stage} {q : ℕ → ℝ} (h : s.Little q) :
    s.Little (fun i => 2 * accuracy (q i)) :=
  (s.little_const (2 : ℝ)).mul (accuracy_little h)

theorem accuracy_ge {q : ℝ} (h : 0 ≤ q) : q ≤ accuracy q := by
  have hd : q ≤ budget q := by unfold budget;linarith [show 0 ≤ q^8 by positivity,sq_nonneg q]
  have hd' : 0 ≤ budget q := h.trans hd
  have hr : 0 ≤ loss q (budget q) := by unfold loss;positivity
  unfold accuracy
  by_cases hq : q ≤ 1
  · linarith [show 0 ≤ (budget q)^4 by positivity]
  · have hh := pow_le_pow_right₀ (show 1 ≤ budget q by linarith) (show 1 ≤ 4 by decide)
    rw [pow_one] at hh
    linarith

theorem error_tendsto {q : ℕ → ℝ} (h : Tendsto q atTop atTop) :
    Tendsto (fun i => exp (-accuracy (q i))) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => accuracy (q i)) atTop atTop :=
    tendsto_atTop_mono' _ ((h.eventually (eventually_ge_atTop 0)).mono
      (fun _ hq => accuracy_ge hq)) h
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)

end AbsoluteHodge.Bridge.SeedCoarseRoot
