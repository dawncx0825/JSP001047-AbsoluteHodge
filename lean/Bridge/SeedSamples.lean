module
public import Bridge.SeedNear
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds

/-! Quantitative sampling in the connected component of a moving solution.
The bound on the common degree and the heights does not depend on the
neighborhood. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open Filter OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds
open scoped Topology

theorem connected_samples {ι σ : Type} [Fintype ι] [Fintype σ] (idx : σ → ι)
    {K : Stage} {q err : ℕ → ℝ} (hq : K.Little q) (he : Tendsto err atTop (𝓝 0))
    (x : ι → ℂ) :
    ∃ r : ℕ → ℝ, K.Little r ∧ Tendsto r atTop atTop ∧ (∀ n, q n ≤ r n) ∧
      ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ e : Equations idx, e.Costs (q n) →
        ∀ b : ι → ℂ, ‖b - x‖ ≤ err n → e.Solves (b ∘ idx) b →
          ∃ S : Set (ι → ℂ), b ∈ S ∧ IsPreconnected S ∧ S ⊆ U ∧
            (∀ y ∈ S, e.Solves (y ∘ idx) y) ∧ ∃ y ∈ S, Low (r n) y := by
  obtain ⟨N,hN⟩ := zero_transfer (σ ⊕ ι)
  obtain ⟨M,hM⟩ := sample_signs ((σ ⊕ ι) ⊕ (σ ⊕ ι))
  obtain ⟨C,hC⟩ := join_low
  let v := fun n => max (q n) (Real.log (K.k n))
  let w := fun n => max (v n ^ N) (v n)
  let r := fun n => max (v n) (C * w n ^ M)
  have vl : K.Little v := hq.max (little_log K)
  have wl : K.Little w := (vl.pow N).max vl
  have vt : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right ..) (Real.tendsto_log_atTop.comp K.grows)
  have wt : Tendsto w atTop atTop := tendsto_atTop_mono (fun _ => le_max_right ..) vt
  refine ⟨r,vl.max ((K.little_const C).mul (wl.pow M)),
    tendsto_atTop_mono (fun _ => le_max_left ..) vt,
    fun n => le_trans (le_max_left ..) (le_max_left ..),fun U hu => ?_⟩
  filter_upwards [cell_near idx wt he hu,
    vt.eventually (eventually_ge_atTop ((Nat.card (σ ⊕ ι) : ℝ) + 4)),
    wt.eventually (eventually_ge_atTop ((Nat.card ((σ ⊕ ι) ⊕ (σ ⊕ ι)) : ℝ) + 4)),
    wt.eventually (eventually_ge_atTop 1)] with n hn hv hw hw'
  intro e hc b hb hs
  let a := splitParts (pairCoords idx b)
  obtain ⟨T,ha,ht,hsign,z,hz,hz'⟩ := hM _ hw a
  refine ⟨unpack '' T,⟨a,ha,?_⟩,ht.image unpack continuous_unpack.continuousOn,?_,?_,
    unpack z,⟨z,hz,rfl⟩,?_⟩
  · unfold unpack a
    rw [join_split]
    rfl
  · rintro _ ⟨u,hu',rfl⟩
    exact hn b hb u (hsign u hu')
  · rintro _ ⟨u,hu',rfl⟩
    have hh := hN (v n) hv a u (fun P hp => hsign u hu' P (hp.weaken (le_max_left ..)))
    apply hh.solves (hc.weaken (le_max_left ..))
    unfold a
    rw [join_split]
    exact hs
  · have h := (hC (one_le_pow₀ hw') hz').weaken (show C * w n ^ M ≤ r n from le_max_right ..)
    obtain ⟨E,hf,hd,hm,hh⟩ := h
    exact ⟨E,hf,hd,fun i => hm (.inr i),fun i => hh (.inr i)⟩

end AbsoluteHodge.Bridge.SeedRetention

