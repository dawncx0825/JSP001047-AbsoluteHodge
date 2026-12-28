module
public import Bridge.ZeroExtend
public import Bridge.Measured
public import Bridge.DescendNFOrbit

/-! The number-field reduction with no lift, support or orbit hypothesis.
The Hodge property is required only on the original geometric fiber. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Groups MumfordTate Cardinal

variable {geo : GeoPred} {T : Sys ⊥ Unit}

theorem algebraic_transfer (h : ComparisonInputs geo T) (reads : ReadsSchemes geo) :
    AlgebraicCase := by
  intro Z hs hp j i z hz
  obtain ⟨K,_,_,u,Y,hY,hP,f,hf⟩ := descend_nf Z hs hp
  let s := (i.toRingHom.comp u).toRatAlgHom
  have e : i.toRingHom.comp u = s.toRingHom := rfl
  obtain ⟨v,rfl⟩ := (hf.bijective_pullB ℚ (2*(j:ℤ)) (Geo.hol_pt_comp e)).surjective z
  have hf' : FiniteColumns Y j s v := fun _ b => descended_columns hY hP hf j s i e v hz b
  obtain ⟨w,hw,hfin⟩ := zero_extend Y j s v hf'
  obtain ⟨m,r,X,hX,hr,hmat⟩ := reads (postQ Y) (smooth_postQ Y hY) (projective_postQ Y hP) j
  have H := finite_post Y j r X hr (h.etale X hX) w hfin
  have sq : Sp.map u ≫ Sp.map (algebraMap ℚ K) = Sp.map (algebraMap ℚ qbar) := by
    rw [← Sp.map_comp,Subsingleton.elim (u.comp (algebraMap ℚ K)) (algebraMap ℚ qbar)]
  let g := f.comp' (toPostQ Y) _ sq
  have eq : pullQ (postQ Y) j g i w = f.pullB ℚ (2*(j:ℤ)) (Geo.hol_pt_comp e) v := by
    rw [← hw]
    exact Cell.Along.pullB_comp' ℚ (2*(j:ℤ)) (Geo.hol_pt_comp e)
      (Geo.hol_pt_comp (Subsingleton.elim (s.toRingHom.comp (algebraMap ℚ K))
        (Algebra.ofId ℚ ℂ).toRingHom)) _ sq f (toPostQ Y) w
  rw [← eq] at hz ⊢
  exact paired_of_pullQ_finite h hX (postQ Y) j r hr hmat w H
    ((trdeg_eq_zero_iff.mpr inferInstance).trans_lt aleph0_pos) Z g i hz

theorem target_of_measured (h : Measured geo T) (reads : ReadsSchemes geo)
    (hl : HasLifts) : JSP001047 :=
  (target_of_lifts hl).mpr (algebraic_transfer h.comparison reads)

end AbsoluteHodge.Bridge
