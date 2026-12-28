module
public import Bridge.SeedCoarseRoot
public import Bridge.SeedHall
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GaussianSubdisks
public import Mathlib.Analysis.Convex.PathConnected

/-! Restrict the analytic branch at the sample to a Gaussian rational
subdisk. Paths to the cropped points remain on the selected component. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedCoarseRoot
open OAI.NumberTheory.Transcendence SeedRetention
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems Metric Real
variable {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {e : Equations idx}

/-- Crop any analytic sheet with controlled center. Connectivity is
proved in the image of the original parameter ball, even if the new
ball does not contain the old center. -/
theorem crop_sheet (S : Skin ℂ e) (y p : S.Z.A →ₐ[S.E] ℂ) {K err : ℝ}
    (L : ArchSheet S (p ∘ S.Z.b) K err)
    (hp : L.point ((p ∘ S.Z.b) ∘ idx) = p)
    (hK : 0 ≤ K) (hn : ‖(p ∘ S.Z.b) ∘ idx‖ ≤ exp K) :
    ∃ (a : σ → ℂ) (r : ℝ), 0 < r ∧ Gaussian (Crop.price K) a r ∧
      ∃ D : Disk (skinHall S y) σ, D.center = a ∧ D.r = r ∧ D.On (S.Z.b ∘ idx) ∧
        ∀ z ∈ D.ball, ‖D.pt z ∘ S.Z.b - p ∘ S.Z.b‖ ≤ err ∧
          JoinedIn {u : (skinHall S y).Pt | ‖u ∘ S.Z.b - p ∘ S.Z.b‖ ≤ err}
            (skinPt S y p) (D.pt z) := by
  let F := skinDisk S y L
  obtain ⟨a,r,hr,hg,hsub⟩ := Crop.inside hK hn
  have hs : ball a r ⊆ F.ball := hsub
  let D : Disk (skinHall S y) σ := ⟨a,r,hr,F.pt,fun b => (F.holo b).mono hs⟩
  refine ⟨a,r,hr,hg,D,rfl,rfl,?_,?_⟩
  · exact fun z hz => funext (L.lift z (hs hz))
  intro z hz
  refine ⟨L.close z (hs hz),?_⟩
  have hc : F.center ∈ F.ball := mem_ball_self F.pos
  have hconn : IsPathConnected F.ball :=
    (convex_ball F.center F.r).isPathConnected ⟨F.center,hc⟩
  have hpath := (hconn.joinedIn F.center hc z (hs hz)).map (skinDisk_continuous S y L)
  have he : F.pt F.center = skinPt S y p := congrArg (skinPt S y) hp
  rw [he] at hpath
  apply hpath.mono
  rintro _ ⟨t,ht,rfl⟩
  exact L.close t ht

/-- A low-height solution on this component gives both a Gaussian
disk and paths from that solution with the same uniform coordinate bound. -/
theorem coarse_disk (S : Skin ℂ e) (y p : S.Z.A →ₐ[S.E] ℂ)
    {q : ℝ} (hq : 10 ≤ q) (hc : (Nat.card σ : ℝ) + 1 ≤ q) (hi : (Nat.card ι : ℝ) ≤ q)
    (he : e.Bounded q) (hx : Low q (p ∘ S.Z.b)) (hn : ‖p ∘ S.Z.b‖ ≤ q) :
    ∃ (a : σ → ℂ) (r : ℝ), 0 < r ∧ Gaussian (Crop.price (2 * accuracy q)) a r ∧
      ∃ D : Disk (skinHall S y) σ, D.center = a ∧ D.r = r ∧ D.On (S.Z.b ∘ idx) ∧
        ∀ z ∈ D.ball, ‖D.pt z ∘ S.Z.b - p ∘ S.Z.b‖ ≤ exp (-accuracy q) ∧
          JoinedIn {u : (skinHall S y).Pt | ‖u ∘ S.Z.b - p ∘ S.Z.b‖ ≤ exp (-accuracy q)}
            (skinPt S y p) (D.pt z) := by
  obtain ⟨L,hp⟩ := coarse_sheet S p hq hc hi he hx hn
  have hq' : 0 ≤ q := by linarith
  have ha := accuracy_ge hq'
  have hl : ‖(p ∘ S.Z.b) ∘ idx‖ ≤ q :=
    (pi_norm_le_iff_of_nonneg hq').mpr fun i => (norm_le_pi_norm _ (idx i)).trans hn
  exact crop_sheet S y p L hp (by linarith)
    (hl.trans (by linarith [add_one_le_exp (2 * accuracy q)]))

theorem gaussian_little {s : Stage} {q : ℕ → ℝ} (h : s.Little q) :
    s.Little (fun i => Crop.price (2 * accuracy (q i))) :=
  Crop.little_price (log_radius_little h)

end AbsoluteHodge.Bridge.SeedCoarseRoot
