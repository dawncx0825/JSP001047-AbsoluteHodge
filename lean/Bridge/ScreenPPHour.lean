module
public import Bridge.ScreenPPFramed
public import Bridge.ScreenDirect
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import Bridge.SeedCompact
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-! Specialize the packet hypotheses on a marked base with constant motion.
Keep the geometric frame compatibility and the block estimates explicit. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open HodgeBounds SchwarzBounds MarkedSystems Filter _root_.Topology LimitStates

variable [Digit] {H : Hall} {J Z : Type} [Fintype J] [DecidableEq J]
    (D : J → UnmarkedBlock H.A H.Mark) (fr : ∀ j, (D j).Frames)

@[implicit_reducible] def chapel : Chapel where
  A := H.A
  smooth := by
    have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
    have : Algebra.FinitePresentation ℚ H.E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Algebra.Etale ℚ H.E := .mk
    exact .comp ℚ H.E H.A
  sheet := none
  T := H.Mark
  flow x _ := x
  J := J
  f := D

@[implicit_reducible] def hour (b : MarkedOrbitBranch H Z) : Hour (chapel D) Z where
  leaf := b.leaf
  b := b.coord
  u _ := Polynomial.X
  visit i s := ⟨b.y i s,fr⟩

lemma arithmetic (b : MarkedOrbitBranch H Z)
    (notes : ∀ j, ∃ v, (hour D fr b).Sounds j v) :
    (hour D fr b).Arithmetic where
  mem := b.mem
  coeff j m := by
    change ((Polynomial.X : Polynomial qbar).coeff m : ℂ) ∈ b.leaf.D
    simp only [Polynomial.coeff_X]
    split <;> simp
  zero _ := Polynomial.coeff_X_zero
  first _ _ := Polynomial.coeff_X_one
  notes := notes

variable {u : Ultrafilter ℕ} {b : ℕ → MarkedOrbitBranch H Z}

lemma height_spread (ii : Complex.I ∈ H.E) (cluster : MarkedOrbitBranch.Clusters u b)
    {U : Set H.Mark} (hu : U ∈ 𝓝 H.zero) (shown : ∀ j, (D j).ShownOn U H.eval (fr j))
    (notes : ∀ᶠ i in u, ∀ j, ∃ v, (hour D fr (b i)).Sounds j v) :
    HeightSpread u (fun i => hour D fr (b i)) := by
  let := mark_compact H
  refine ⟨?_,⟨H.zero,H.eval,?_,?_,Sheet.walk_none H.eval H.zero,cluster,U,hu,?_⟩,
    Eventually.of_forall fun _ _ => rfl,notes.mono fun i n => arithmetic D fr (b i) n⟩
  · let x : H.E := ⟨Complex.I,ii⟩
    have hx : x ^ 2 = -1 := by
      apply Subtype.ext
      change Complex.I ^ 2 = -1
      exact Complex.I_sq
    exact ⟨algebraMap H.E H.A x,by rw [← map_pow,hx,map_neg,map_one]⟩
  · obtain ⟨K,⟨hk,hc⟩,-⟩ := (compact_basis_nhds H.zero).mem_iff.mp univ_mem
    exact ⟨K,hk,hc⟩
  · intro x
    change ContinuousAt (fun y => H.loc y (show H.A from x)) H.zero
    exact ((Sol.continuous_apply (show H.A from x)).comp H.loc.continuous).continuousAt
  · refine (cluster U hu).mono ?_
    intro n hn i p
    refine ⟨hn p,?_,shown⟩
    ext x
    change H.loc ((b n).y i p.site) x = p.aut ((b n).pt x)
    rw [(b n).loc_y p, Branch.returnPt_apply]

variable {k : LogScale u} {α : ℝ}

lemma coordinate_growth (h : BranchHeight k (fun i => (b i).toBranch) α) :
    CoordinateGrowth k (fun i => hour D fr (b i)) α := by
  refine ⟨h.log,fun x => ?_⟩
  change (fun n => Arith.height ((b n).coord x)) =O[↑u] _
  have eq (n) : Arith.height ((b n).coord x) = Arith.height ((b n).pt x) :=
    (Arith.height_map qbar.val ((b n).coord x)).symm
  simp_rw [eq]
  exact h.cost x

theorem environment (ii : Complex.I ∈ H.E) {S : Scale ℕ} {k : LogScale S.U}
    {τ : Type} [Fintype τ] {v : τ → H.A} (hv : Algebra.adjoin H.E (Set.range v) = ⊤)
    {lo hi : ℝ} (w : Window α lo hi) (hu : (u : Filter ℕ) ≤ atTop)
    {U : Set H.Mark} {r : ℝ} (sch : Scheduled u v α U r S k b)
    {V : Set H.Mark} (hn : V ∈ 𝓝 H.zero) (shown : ∀ j, (D j).ShownOn V H.eval (fr j))
    (notes : ∀ᶠ i in S.U, ∀ j, ∃ z, (hour D fr (b i)).Sounds j z)
    (E : ArchCharts (chapel D)) {N : ℕ} (hnN : 1 ≤ N) (plays : ∀ j, (E j).Plays N) :
    KEnv k (fun i => hour D fr (b i)) E N α := by
  have cluster : MarkedOrbitBranch.Clusters S.U b := by
    rw [sch.ultra]
    exact fun _ h => (sch.cluster _ h).filter_mono hu
  have lower := (max_lt_iff.mp w.lower).2
  have bill := blade_of_m1 k _ (MarkedOrbitBranch.Clusters.returns cluster) v hv
    (α := α) (Eventually.of_forall sch.price)
  exact ⟨sch.scale.tr.large,height_spread D fr ii cluster hn shown notes,plays,hnN,
    ⟨w.pos,by linarith [w.open_lt,w.upper]⟩,coordinate_growth D fr bill⟩

end AbsoluteHodge.Bridge.PP
