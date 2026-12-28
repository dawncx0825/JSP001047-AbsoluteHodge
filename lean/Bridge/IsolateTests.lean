module
public import Bridge.IsolateFrame

/-! From local residue and packet comparison rules to the finite Tests of
the marked-row argument. The lower bound is proved, rather than postulated
for a quotient that need not itself be a Hodge structure. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Submodule Filter Topology OAI.NumberTheory.Transcendence MumfordTate.Spec
variable {n : Type} [Fintype n] [DecidableEq n] {q m : ℕ}
    {G : Filtration n} {B : Pairing n}

/-- For a Hodge vector the polar row is nonzero and kills the first
ordinary step. It automatically kills the active step, its own kernel. -/
theorem polar_row (hg : B.Pure G) {v : n → ℂ} (hv : v ∈ G 0)
    (hr : star v = v) (hne : v ≠ 0) :
    B.h v ≠ 0 ∧ G 1 ≤ LinearMap.ker (B.h v) := by
  constructor
  · intro h
    have hh := hg.pos 0 v hne hv (by simpa [hr])
    have hz : (B.h v) v = 0 := by rw [h];rfl
    unfold Pairing.h at hz
    change star v ⬝ᵥ B.Q *ᵥ v = 0 at hz
    simp [hz] at hh
  · intro w hw
    change star v ⬝ᵥ B.Q *ᵥ w = 0
    rw [hr]
    exact hg.iso 0 v w hv (by simpa using hw)

/-- Local residue rule on smaller flags in uniformly bounded coordinates.
The active flag uses a separate frame. The kernel is only required to lie
in the active hyperplane. -/
def ResidueRule (N : ℕ) (G : Filtration n) (e : (n → ℂ) →ₗ[ℂ] ℂ)
    (π : Proj n q) (P : ℕ → Proj n q) (R η err quotient : ℝ) : Prop :=
  ∀ L : Lift n q, Function.RightInverse L π →
    trimmed N G π L ≤ G →
    (∃ C : ℝ, ∀ᶠ k in atTop, ∀ x z, P k z = 0 → ‖x‖ + ‖z‖ ≤ C * ‖L x + z‖) →
    ∀ᶠ k in atTop,
      2 * R * q + 2 * η * (finrank ℂ ((LinearMap.ker e).map (P k).toLinearMap) : ℝ) +
        2 * (1 - η) * indexSum N (fun j => ((trimmed N G π L) j).map (P k).toLinearMap)
          ≤ quotient + err

/-- Lemma 3.2 with arbitrary codimension and a moving real kernel. -/
theorem residue_lower (hg : B.Pure G) {e : (n → ℂ) →ₗ[ℂ] ℂ} (he : e ≠ 0)
    {π : Proj n q} {P : ℕ → Proj n q} (hp : Tendsto P atTop (𝓝 π))
    (hs : Function.Surjective π) (hr : ∀ x, π (star x) = star (π x))
    (hk : ∀ᶠ k in atTop, Function.Surjective (P k) ∧
      LinearMap.ker (P k).toLinearMap ≤ LinearMap.ker e)
    {R η err quotient : ℝ} (hη : η ≤ 1) (h : ResidueRule B.L G e π P R η err quotient) :
    2 * R * q + 2 * η * ((q : ℝ) - 1) ≤ quotient + err := by
  obtain ⟨l,hl,hle⟩ := adapted_section π.toLinearMap hs G hg.anti B.L hg.top hg.bot
  let L := l.toContinuousLinearMap
  have hL : Function.RightInverse L π := hl
  have hbound := uniform_sum hp hL
  have ha := h L hL (trimmed_le hg π L hle) hbound
  obtain ⟨C,hc⟩ := hbound
  obtain ⟨k,ha',⟨hs',hk'⟩,hc'⟩ := (ha.and (hk.and hc)).exists
  rw [active_dim e he (P k).toLinearMap hs' hk',
    trimmed_index G π (P k) L B.L (moving_injective hc')] at ha'
  have hi := index_nonneg hg π.toLinearMap hs hr B.L
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hη)) hi)) ha'

/-- Only the upper comparisons from the simultaneous packet test are
data. There is no lower field. -/
structure PacketComparison (e : (n → ℂ) →ₗ[ℂ] ℂ) (G : Filtration n)
    (q m : ℕ) where
  R : ℝ
  η : ℝ
  err : ℝ
  quotient : ℝ
  pushed : Fin q → ℝ
  original : Fin q → Fin m → ℝ
  translated : Fin q → Fin m → ℝ
  positive : 0 < η
  bounded : η ≤ 1
  small : 0 ≤ err ∧ 4 * err < η
  joint : quotient ≤ (∑ i, ∑ j, original i j) + err
  transport : ∀ i j, original i j = translated i j
  graded : ∀ i, (∑ j, translated i j) ≤ pushed i
  line : G 1 ≤ LinearMap.ker e → ∀ i, pushed i ≤ 2 * R + err

def tests_of_residue (hg : B.Pure G) {e : (n → ℂ) →ₗ[ℂ] ℂ}
    (he : e ≠ 0) (h1 : G 1 ≤ LinearMap.ker e)
    {π : Proj n q} {P : ℕ → Proj n q} (hp : Tendsto P atTop (𝓝 π))
    (hs : Function.Surjective π) (hr : ∀ x, π (star x) = star (π x))
    (hk : ∀ᶠ k in atTop, Function.Surjective (P k) ∧
      LinearMap.ker (P k).toLinearMap ≤ LinearMap.ker e)
    (T : PacketComparison e G q m)
    (h : ResidueRule B.L G e π P T.R T.η T.err T.quotient) : Tests q m :=
  ⟨T.R,T.η,T.err,T.quotient,T.pushed,T.original,T.translated,T.positive,T.small,
    residue_lower hg he hp hs hr hk T.bounded h,T.joint,T.transport,T.graded,T.line h1⟩


omit [DecidableEq n] in
/-- Pass to a real limiting quotient without choosing a limit of bases of
the kernels. Bounded right inverses ensure that the rank does not drop. -/
theorem quotient_subsequence (P : ℕ → Proj n q) (A : ℕ → Lift n q)
    (ha : ∀ k, Function.RightInverse (A k) (P k))
    (hb : ∃ C : ℝ, ∀ k, ‖P k‖ ≤ C ∧ ‖A k‖ ≤ C)
    (hr : ∀ k x, P k (star x) = star (P k x)) :
    ∃ (φ : ℕ → ℕ) (π : Proj n q), StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 π) ∧
      Function.Surjective π ∧ ∀ x, π (star x) = star (π x) := by
  obtain ⟨C,hC⟩ := hb
  let s := fun k => (P k,A k)
  have hs (k : ℕ) : s k ∈ Metric.closedBall 0 C :=
    mem_closedBall_zero_iff.mpr (max_le (hC k).1 (hC k).2)
  obtain ⟨⟨π,L⟩,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hs
  have hp : Tendsto (P ∘ φ) atTop (𝓝 π) := ht.fst_nhds
  refine ⟨φ,π,hφ,hp,?_,?_⟩
  · intro y
    have hc : Continuous (fun z : Proj n q × Lift n q => z.1 (z.2 y)) := by fun_prop
    have he : (fun z : Proj n q × Lift n q => z.1 (z.2 y)) ∘ s ∘ φ =
        fun _ => y := funext (fun k => ha (φ k) y)
    have hl := (hc.tendsto (π,L)).comp ht
    rw [he] at hl
    exact ⟨L y,tendsto_nhds_unique hl tendsto_const_nhds⟩
  · intro x
    have hc (y : n → ℂ) : Continuous (fun z : Proj n q => z y) := by fun_prop
    have hl := ((hc (star x)).tendsto π).comp hp
    exact tendsto_nhds_unique hl ((((hc x).tendsto π).comp hp).star.congr
      (fun k => (hr (φ k) x).symm))

/-- Selection occurs after extracting the real limit. Only one simultaneous
comparison is needed for each selected quotient, with its own R and η. -/
theorem rank_one (hg : B.Pure G) {e : (n → ℂ) →ₗ[ℂ] ℂ}
    (he : e ≠ 0) (h1 : G 1 ≤ LinearMap.ker e)
    (P : ℕ → Proj n q) (A : ℕ → Lift n q)
    (ha : ∀ k, Function.RightInverse (A k) (P k))
    (hb : ∃ C : ℝ, ∀ k, ‖P k‖ ≤ C ∧ ‖A k‖ ≤ C)
    (hr : ∀ k x, P k (star x) = star (P k x))
    (hk : ∀ k, LinearMap.ker (P k).toLinearMap ≤ LinearMap.ker e)
    (select : ∀ (φ : ℕ → ℕ) (π : Proj n q), StrictMono φ → Tendsto (P ∘ φ) atTop (𝓝 π) →
      Function.Surjective π → (∀ x, π (star x) = star (π x)) →
      ∃ m, ∃ T : PacketComparison e G q m,
        ResidueRule B.L G e π (P ∘ φ) T.R T.η T.err T.quotient) :
    q ≤ 1 := by
  obtain ⟨φ,π,hφ,hp,hs,hreal⟩ := quotient_subsequence P A ha hb hr
  obtain ⟨m,T,hT⟩ := select φ π hφ hp hs hreal
  exact (tests_of_residue hg he h1 hp hs hreal
    (Eventually.of_forall (fun k => ⟨(ha (φ k)).surjective,hk (φ k)⟩)) T hT).rank_le_one

end AbsoluteHodge.Isolate
