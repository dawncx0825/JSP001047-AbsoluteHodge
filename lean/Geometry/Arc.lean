module

public import Geometry.Chart

/-! A nonempty complex analytic set with no isolated point contains
a nonconstant analytic disk. No hypothesis of smoothness is needed. -/

public section
namespace AbsoluteHodge.Analytic
open Filter Topology Function Set

theorem arc_of_no_iso {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {S : Set E}

    (hc : Cut S) (hs : S.Nonempty) (hn : ∀ x ∈ S, ¬ Iso S x) : Arc S := by
  classical
  by_cases h : NoRegular S
  · obtain ⟨x,hx⟩ := hs
    have hopen := h.open_set hc
    rcases subsingleton_or_nontrivial E with hE|hE
    · exact False.elim (hn x hx (Eventually.of_forall fun y _ => hE.elim _ _))
    obtain ⟨v,hv⟩ := exists_ne (0 : E)
    let g : ℂ → E := fun z => x + z • v
    have ha : AnalyticAt ℂ g 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hg : g 0 = x := by simp [g]
    refine ⟨g,ha,ha.continuousAt.eventually (hopen.eventually_mem (hg.symm ▸ hx)),?_⟩
    intro he
    obtain ⟨z,he',hz⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have h0 : z • v = 0 := by simpa [g] using he'
    exact (smul_ne_zero (show z ≠ 0 from hz) hv) h0
  obtain ⟨x,hx,H,hH,P,B,hB,hPB,hBP⟩ := chart h
  obtain ⟨U,hU,hu,hxU⟩ := mem_nhds_iff.mp hPB
  have hbx := hPB.self_of_nhds hx
  obtain ⟨W,hW,hw,hxW⟩ := mem_nhds_iff.mp
    ((hB.eventually_analyticAt.and hBP).and
      (hB.continuousAt.eventually (hu.eventually_mem (show B (P x) ∈ U by rwa [hbx]))))
  let T := W ∩ B ⁻¹' S
  have hT : T.Nonempty := ⟨P x,hxW,show B (P x) ∈ S by rwa [hbx]⟩
  have ht : Cut T := by
    rintro y ⟨hy,hys⟩
    obtain ⟨ι,hι,f,hf,he⟩ := hc (B y) hys
    have ha := (hW hy).1.1
    refine ⟨ι,hι,fun i => f i ∘ B,fun i => (hf i).comp ha,?_⟩
    filter_upwards [hw.mem_nhds hy,ha.continuousAt.eventually he] with z hz he'
    exact ⟨fun hh => he'.mp hh.2,fun hh => ⟨hz,he'.mpr hh⟩⟩
  have hi : ∀ y ∈ T, ¬ Iso T y := by
    rintro y ⟨hy,hys⟩ hyi
    apply hn (B y) hys
    obtain ⟨⟨_,he⟩,hu'⟩ := hW hy
    have hp : Tendsto P (𝓝 (B y)) (𝓝 y) := by
      have h : Tendsto P (𝓝 (B y)) (𝓝 (P (B y))) := P.continuous.continuousAt
      rwa [he] at h
    filter_upwards [hu.mem_nhds hu', hp.eventually (hw.eventually_mem hy),
      hp.eventually hyi] with z hz hwz hi' hzs
    have he' : B (P z) = z := hU hz hzs
    have e : P z = y := hi' ⟨hwz,show B (P z) ∈ S by rwa [he']⟩
    exact he'.symm.trans (congrArg B e)
  obtain ⟨g,hg,hgt,hg'⟩ := arc_of_no_iso ht hT hi
  have ha := (hW hgt.self_of_nhds.1).1.1
  refine ⟨B ∘ g,ha.comp hg,hgt.mono (fun _ hh => hh.2),?_⟩
  intro he
  apply hg'
  filter_upwards [hgt,he] with t ht' he'
  exact (hW ht'.1).1.2.symm.trans ((congrArg P he').trans (hW hgt.self_of_nhds.1).1.2)
termination_by Module.finrank ℂ E
decreasing_by simpa using Submodule.finrank_lt_finrank_of_lt hH

end AbsoluteHodge.Analytic
