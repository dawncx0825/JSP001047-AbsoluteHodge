module
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic

/-! Uniform approximation on the full chord, with no initial strip hypothesis. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT Filter Topology
open scoped unitInterval
variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X] [CAT.Space X]

private lemma cut_le (x y : X) {R : ℝ} (hR : 0 ≤ R) :
    x ⊓ shift y R ≤ shift (y ⊓ shift x R) R := by
  rw [shift_inf,shift_shift]
  exact le_inf inf_le_right (inf_le_left.trans (le_shift _ (add_nonneg hR hR)))

private lemma cut_dist (x y : X) {R : ℝ} (hR : 0 ≤ R) :
    dist (x ⊓ shift y R) x ≤ dist (clip x y R) x := by
  have e : x ⊓ shift y R = x ⊓ clip x y R :=
    le_antisymm (le_inf inf_le_left le_sup_left)
      (le_inf inf_le_left (inf_le_right.trans (clip_strip x y hR).1))
  rw [e]
  simpa using dist_inf_le x (clip x y R) x x

private lemma squeeze_dist {u v w : X} (h : u ≤ v) (k : v ≤ w) :
    dist v w ≤ dist u w := by
  simpa [sup_eq_right.mpr h,sup_eq_left.mpr k] using dist_sup_le u v w v

theorem mesh_error (x y : X) (p : ℕ) {δ : ℝ} (hd : 0 ≤ δ) (t : unitInterval) :
    dist (mesh p δ x y t) (chord x y t) ≤ δ +
      (dist (clip x y (p*δ)) x + dist (clip y x (p*δ)) y) := by
  let R := (p:ℝ)*δ
  have hR : 0 ≤ R := by unfold R; positivity
  let a := x ⊓ shift y R
  let b := y ⊓ shift x R
  have st : Strip a b R := ⟨cut_le _ _ hR,cut_le _ _ hR⟩
  have sub : mesh p δ a b t ≤ mesh p δ x y t := by
    apply Finset.sup'_le
    intro i hi
    refine le_trans ?_ (Finset.le_sup' _ hi)
    exact inf_le_inf (shift_mono_left _ inf_le_left) (shift_mono_left _ inf_le_left)
  refine (squeeze_dist sub (mesh_le_chord ..)).trans
    ((dist_triangle _ (chord a b t) _).trans (add_le_add (strip_mesh hd st t).dist_le
      ((dist_chord_le ..).trans (add_le_add ?_ ?_))))
  · exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ t.2.1)).trans (cut_dist _ _ hR)
  · exact (mul_le_of_le_one_left dist_nonneg t.2.2).trans (cut_dist _ _ hR)

theorem fine_mesh (x y : X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ t : unitInterval,
      dist (mesh p (ε/3) x y t) (chord x y t) < ε := by
  have grow : Tendsto (fun p : ℕ => (p:ℝ)*(ε/3)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h (u v : X) := ((tendsto_clip u v).comp grow).eventually
    (Metric.ball_mem_nhds u (by positivity : 0 < ε/3))
  filter_upwards [h x y,h y x] with p h1 h2 t
  apply (mesh_error x y p (by positivity : 0 ≤ ε/3) t).trans_lt
  change dist (clip x y (p*(ε/3))) x < ε/3 at h1
  change dist (clip y x (p*(ε/3))) y < ε/3 at h2
  linarith
#print axioms mesh_error
#print axioms fine_mesh
end AbsoluteHodge.Bridge.K1
