module
public import Bridge.SeedOffers
public import Bridge.SeedFineGap
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootComponents
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootSpecialization

/-! All gap, precision, integrality, and uniform return conditions at a
common integer scale. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Real OAI.NumberTheory.Transcendence PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
variable {ι σ : Type} [Fintype ι] [Fintype σ] {W : Hall}
    {g : ι → W.A} {idx : σ → ι} {c : ℕ → Couple W g idx} {K k : Stage} {κ η l γ : ℝ}

theorem course_cheap (hc : Course c K κ η) (ht : Retimed K k l) :
    ∃ q : ℕ → ℝ, k.Little q ∧ ∀ n, (c n).Cheap (q n) ∧ (c n).e.Costs (q n) := by
  obtain ⟨u,hu,h⟩ := hc.cheap
  obtain ⟨d,hd⟩ := Costs.of_prerequisites σ ι idx
  have hs := ((K.little_const (2:ℝ)).max hu).pow d
  refine ⟨_,(ht.stable _).mpr (hu.max hs),fun n => ?_⟩
  have paid := hd (max 2 (u n)) (le_max_left ..) (c n).e
    ((h n).bounded.weaken (le_max_right ..))
  exact ⟨⟨(h n).bounded.weaken (le_max_left ..),(h n).field.trans (le_max_left ..),
    gaussian_up (h n).gaussian (le_max_left ..)⟩,paid.weaken (le_max_right ..)⟩

theorem course_gap (hc : Course c K κ η) (ht : Retimed K k l)
    (hl : l ∈ Set.Ioo (1-κ) 1) (hg : γ ∈ Set.Ioo ((1-κ)/l) 1)
    (q : ℕ → ℝ) (hq : k.Little q) :
    ∀ᶠ n in atTop, (c n).Gap (k.k n) γ (q n) := by
  obtain ⟨u,hu,h⟩ := hc.cheap
  have gap := fine_gap σ (W.a ∘ g ∘ idx) κ hc.κ_mem l hl γ hg ι idx K k ht _
    (hq.max ((ht.stable _).mpr hu))
  filter_upwards [gap] with n hn
  obtain ⟨hr,hv⟩ := hn (hc.separates n)
  have he : (c n).link.fine.disk = omega (W.a ∘ g ∘ idx) (K.k n) := by
    unfold Port.disk
    rw [(c n).center,hc.radius n]
  constructor
  · intro P hp hne A hA
    rw [he] at hA
    exact hr P (hp.weaken (le_max_left ..)) hne A hA
  · intro P hp A hA
    have hs := (c n).base.2.solves.map ((c n).link.fine.surface.pt A).toRingHom
    have hb : (c n).e.Solves A ((c n).fineB A) := by
      change (c n).e.Solves ((c n).link.fine.surface.pt A ∘ (c n).pass.ψ ∘ g ∘ idx)
        ((c n).fineB A) at hs
      rwa [(c n).fine_on A hA] at hs
    rw [he] at hA
    exact or_iff_not_imp_left.mpr (hv _ ((h n).bounded.weaken (le_max_right ..))
      A hA _ hb P (hp.weaken (le_max_left ..)))

theorem fly_of_returns (ret : Returns) : Fly := by
  intro ι σ _ _ _ W g idx c K κ η hc l hl γ hg α ha
  have hl₁ := (le_max_left ..).trans_lt hl.1
  have hl₂ := (le_max_right ..).trans_lt hl.1
  have hk := sub_pos.mpr hc.κ_mem.2
  have he := sub_pos.mpr hc.η_mem.2
  have hl' := hk.trans hl₁
  obtain ⟨k,ht⟩ := scale_decimation K l ⟨hl',hl.2⟩
  refine ⟨k,ht.eq,hc.gen,hc.inj,hc.closing,course_cheap hc ht,
    fun n => ⟨_,ht.eq n⟩,?_,⟨(div_pos hk hl').trans hg.1,hg.2⟩,
    ⟨(div_pos he hl').trans ha.1,ha.2⟩,course_gap hc ht ⟨hl₁,hl.2⟩ hg,?_⟩
  · intro r
    obtain ⟨err,herr,h⟩ := hc.precision
    filter_upwards [ht.fast err herr r] with n hn
    exact fun z hz => (h n z hz).trans ((le_abs_self _).trans hn)
  · intro H w τ _ h
    exact course_offers ret hc ht ⟨hl₂,hl.2⟩ ha w h

theorem trails_of_launch (launch : Launch) (fly : Fly) : Trails := by
  intro W ι _ g hg i hi
  obtain ⟨m,idx,h0,c,K,κ,η,hc,_⟩ := launch W ι g hg i hi
  obtain ⟨l,hlo,hhi⟩ := exists_between (max_lt (sub_lt_self (1:ℝ) hc.κ_mem.1)
    (sub_lt_self (1:ℝ) hc.η_mem.1))
  have hl := (max_lt_iff.mp hlo)
  have lp := (sub_pos.mpr hc.κ_mem.2).trans hl.1
  obtain ⟨γ,hγ⟩ := exists_between ((div_lt_one lp).mpr hl.1)
  obtain ⟨α,hα⟩ := exists_between ((div_lt_one lp).mpr hl.2)
  obtain ⟨k,_,h⟩ := fly hc l ⟨hlo,hhi⟩ γ hγ α hα
  exact ⟨m,idx,h0,c,k,γ,α,h⟩

end AbsoluteHodge.Bridge

