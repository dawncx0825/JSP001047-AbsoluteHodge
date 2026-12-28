module
public import Bridge.SeedTwin
public import Bridge.SeedCompanion
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds

/-! Join the two disks through the same component inside every prescribed
neighborhood, with a common subpower budget independent of that neighborhood. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter OAI.NumberTheory.Transcendence
open PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems SeedRetention
open scoped Topology

theorem twins {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {W : Hall}
    {g : ι → W.A} (hg : Generates W g) {K : Stage} {κ : ℝ} {e : ℕ → Equations idx}
    (h : Seed K (W.a ∘ g) κ e) :
    ∃ q err : ℕ → ℝ, K.Little q ∧ K.Faint err ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, Nonempty (TwinStep g (e n) (K.k n) (q n) (err n) ε) := by
  obtain ⟨L,hL,hI,hfin⟩ := ground W.E
  obtain ⟨q,err,hq,he,hb⟩ := algebraic_branch σ ι idx K _ κ e h L
  obtain ⟨v,hv,ht⟩ := companions idx hq he (W.a ∘ g)
  refine ⟨_,err,hq.max hv,he,fun ε hε => ?_⟩
  filter_upwards [hb,ht ε hε,he.tendsto.eventually (gt_mem_nhds hε)] with n hn hc' herr
  obtain ⟨hc,S,hr,hd,⟨b⟩⟩ := hn
  have hi : Complex.I ∈ S.E := hr.choose hI
  let y := b.point (W.a ∘ g ∘ idx)
  obtain ⟨hle,f,hf,hcomm⟩ := map_of_respects hg S (respects_down S hL hr)
  obtain ⟨u,hu,hm⟩ := hall_component (g := g) S y hi hle f hf hcomm
  have hf' : u.ψ ∘ g = S.Z.b := by rw [hu];exact hf
  have hy : ‖y ∘ S.Z.b - W.a ∘ g‖ ≤ err n :=
    b.close _ (Metric.mem_ball_self (Real.exp_pos _))
  obtain ⟨D,ho,hg',hclose,γ,hγ⟩ := hc' _ hc S y hy
  let t : Twin (skinHall S y) σ := ⟨skinDisk S y b,D,γ⟩
  have hnear := skinDisk_close S y b u hf'
  have H (p : (skinHall S y).Pt) : u.pt p ∘ g = p ∘ S.Z.b :=
    funext fun i => congrArg p (congrFun hf' i)
  refine ⟨⟨_,u,t,hm,hd.trans (le_max_left ..),hc.bounded.weaken (le_max_left ..),
    gaussian_up hg' (le_max_right ..),rfl,rfl,skinDisk_on S y b u hf',?_,hnear,?_⟩⟩
  · rw [← Function.comp_assoc,hf']
    exact ho
  · rintro p ((⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)|⟨s,rfl⟩)
    · exact (hnear z hz).trans_lt herr
    · rw [H]
      exact hclose z hz
    · rw [H]
      exact hγ s

end AbsoluteHodge.Bridge

