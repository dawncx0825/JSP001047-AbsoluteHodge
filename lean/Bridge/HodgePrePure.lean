module
public import Bridge.HodgePreRows

/-! Rational separation in complementary degrees. The complex Weyl
witness is enough because the locally fixed part has a rational form. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.FixedRows
open OAI.NumberTheory.BirchSwinnertonDyer
open BSD Plate ExtQ Rzn TensorProduct Module Filter Sing CategoryTheory
open scoped Topology Common.Analytic
open AbsoluteHodge.Polar

variable {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (p q : ℕ)
  (hp : X.Proj) (hd : X.Dim (p+q))

include hd in
theorem separate (v) (hv : Fix (weightZero X b p) v)
    (h : ∀ u, Fix (weightZero X b q) u → complementary X b p q hp v u = 0) : v = 0 := by
  by_contra hn
  have := hp
  have hn' : emb ℂ v ≠ 0 := fun h => hn (emb_injective ℂ (h.trans (map_zero _).symm))
  have H : emb ℂ v ∈ (weightZero X b p).F 0 := (fix_iff X b p hp v).mp hv
  obtain ⟨I, hI, i, _, g, a, he⟩ := exists_fs_cup X hp b
  obtain ⟨z,hz,nz⟩ := cross_witness X b p q hp hd g
    (smoothAct_L_exact b 0 i g a he (ps_multiplier b a))
    (emb ℂ v) H (by rwa [changeV_emb]) hn' (hodge_local X b p hp v H)
  rw [changeV_emb] at nz
  let B := complementary X b p q hp
  have hker : hodgeSpace (weightZero X b q) ≤ LinearMap.ker (B v) :=
    fun u hu => LinearMap.mem_ker.mpr (h u ((fix_iff X b q hp u).mpr hu))
  have zero : BC.row (B v) z = 0 :=
    (BC.row_eq_zero _ _).mpr (Submodule.baseChange_mono ℂ hker
      ((hodge_span_complex X b q hp _).mpr hz))
  have eq (w) : extendedCross ℂ B (emb ℂ v) w = BC.row (B v) w := by
    induction w using induction_emb with
    | emb => simp [extendedCross_apply]
    | add => simp [*]
    | smul => simp [*]
  exact nz ((eq z).trans zero)

include hp hd in
theorem tests_pure : Tests (weightZero X b p) := by
  let := complementary_perfect X b p q hp hd
  have hd' : X.Dim (q+p) := by rwa [Nat.add_comm]
  let := complementary_perfect X b q p hp hd'
  have B := (complementary_pair X b p q hp hd).mono (nhds_le_seat b)
  have D := (complementary_pair X b q p hp hd').mono (nhds_le_seat b)
  constructor
  · intro v hv h
    exact separate X b p q hp hd v hv fun u hu => h _ ((fixed_row_iff B.flip u).mp hu)
  · intro e he h
    obtain ⟨v,rfl⟩ := (LinearMap.IsPerfPair.bijective_left (complementary X b q p hp)).surjective e
    rw [separate X b q p hp hd' v ((fixed_row_iff D v).mpr he) h, map_zero]

theorem tests_dim (d : ℕ) (h : X.Proj) (hdim : X.Dim d) : Tests (weightZero X b p) := by
  by_cases lt : d < p
  · exact ⟨fun v _ _ => above_zero X b p d h hdim lt v,
      fun e _ _ => LinearMap.ext fun v => by rw [above_zero X b p d h hdim lt v, map_zero];rfl⟩
  exact tests_pure X b p (d-p) h (by rwa [Nat.add_sub_of_le (Nat.le_of_not_gt lt)])

end AbsoluteHodge.Bridge.FixedRows
