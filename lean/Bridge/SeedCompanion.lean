module
public import Bridge.SeedCrop
public import Bridge.SeedJoin
public import Bridge.SeedSamples
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootComponents

/-! A Gaussian disk on the very same geometric component, joined to the
specified point inside a prescribed neighborhood of the anchor. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter Real OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds SeedCoarseRoot
open scoped Topology
variable {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {e : Equations idx}

def Companion (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ) (x : ι → ℂ) (q ε : ℝ) : Prop :=
  ∃ D : Disk (skinHall S y) σ, D.On (S.Z.b ∘ idx) ∧ Gaussian q D.center D.r ∧
    (∀ z ∈ D.ball, ‖D.pt z ∘ S.Z.b - x‖ < ε) ∧
    JoinedIn {u : (skinHall S y).Pt | ‖u ∘ S.Z.b - x‖ < ε}
      (skinPt S y y) (D.pt D.center)

theorem companion_of_sample (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ)
    {x : ι → ℂ} {q ε : ℝ} (hq : 10 ≤ q) (hs : (Nat.card σ : ℝ) + 1 ≤ q)
    (hi : (Nat.card ι : ℝ) ≤ q) (he : e.Bounded q)
    (hx : ‖x‖ + ε/2 ≤ q) (herr : exp (-accuracy q) < ε/2)
    {U : Set (ι → ℂ)} (hy : y ∘ S.Z.b ∈ U) (hc : IsPreconnected U)
    (hu : U ⊆ Metric.ball x (ε/2)) (ho : ∀ b ∈ U, e.Solves (b ∘ idx) b)
    {b : ι → ℂ} (hb : b ∈ U) (hl : Low q b) :
    Companion S y x (Crop.price (2 * accuracy q)) ε := by
  obtain ⟨p,hp,hj⟩ := skin_join S y U hy hc ho _ Metric.isOpen_ball hu hb
  have hbx : ‖p ∘ S.Z.b - x‖ < ε / 2 := by
    rw [hp,← dist_eq_norm]
    exact hu hb
  have hn : ‖p ∘ S.Z.b‖ ≤ q := by
    linarith [norm_le_norm_sub_add (p ∘ S.Z.b) x]
  rw [← hp] at hl
  obtain ⟨a,r,_,hg,D,ha,hr,hd,hd'⟩ := coarse_disk S y p hq hs hi he hl hn
  have H (u : (skinHall S y).Pt) (h : ‖u ∘ S.Z.b - p ∘ S.Z.b‖ ≤ exp (-accuracy q)) :
      ‖u ∘ S.Z.b - x‖ < ε := by
    have ht := dist_triangle (u ∘ S.Z.b) (p ∘ S.Z.b) x
    simp only [dist_eq_norm] at ht
    linarith
  refine ⟨D,hd,by rw [ha,hr];exact hg,fun z hz => H _ (hd' z hz).1,?_⟩
  have hj' : JoinedIn {u : (skinHall S y).Pt | ‖u ∘ S.Z.b - x‖ < ε}
      (skinPt S y y) (skinPt S y p) := by
    apply hj.mono
    intro u hu'
    change u ∘ S.Z.b ∈ Metric.ball x (ε/2) at hu'
    rw [Metric.mem_ball,dist_eq_norm] at hu'
    exact show ‖u ∘ S.Z.b - x‖ < ε by linarith [exp_pos (-accuracy q)]
  exact hj'.trans ((hd' D.center (Metric.mem_ball_self D.pos)).2.mono
    (fun u hu' => H u hu'))

theorem companions (idx : σ → ι) {K : Stage} {q err : ℕ → ℝ} (hq : K.Little q)
    (he : K.Faint err) (x : ι → ℂ) :
    ∃ v, K.Little v ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ e : Equations idx, e.Costs (q n) → ∀ (S : Skin ℂ e) (y : S.Z.A →ₐ[S.E] ℂ),
        ‖y ∘ S.Z.b - x‖ ≤ err n → Companion S y x (v n) ε := by
  obtain ⟨r,hr,ht,hqr,h⟩ := connected_samples idx hq he.tendsto x
  refine ⟨_,gaussian_little hr,fun ε hε => ?_⟩
  filter_upwards [h _ (Metric.ball_mem_nhds x (half_pos hε)),
    ht.eventually (eventually_ge_atTop 10),
    ht.eventually (eventually_ge_atTop ((Nat.card σ : ℝ) + 1)),
    ht.eventually (eventually_ge_atTop (Nat.card ι : ℝ)),
    ht.eventually (eventually_ge_atTop (‖x‖ + ε/2)),
    (error_tendsto ht).eventually (gt_mem_nhds (half_pos hε))] with n hn hq' hs hi hx herr
  intro e hc S y hy
  obtain ⟨U,hu,hc',hub,ho,b,hb,hl⟩ := hn e hc _ hy (S.Z.face.solves.map y.toRingHom)
  exact companion_of_sample S y hq' hs hi (hc.bounded.weaken (hqr n)) hx herr hu hc' hub ho hb hl

end AbsoluteHodge.Bridge.SeedRetention

