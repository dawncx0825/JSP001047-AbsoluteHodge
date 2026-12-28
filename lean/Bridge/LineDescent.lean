module
public import Bridge.CurveLine

/-! Descent of complex points through a finite morphism. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Polynomial
open scoped Common.Analytic

variable {k R A : Type} [Field k] [CommRing R] [CommRing A] {s : k →+* ℂ}

theorem point_of_range {a : k →+* R} (x : (Sch.spec a).pt s)
    (h : ∀ c, x.val c ∈ s.range) :
    ∃ y : (Sch.spec a).pt (.id k), (Sch.spec a).map s rfl y = x := by
  let u := RingEquiv.ofLeftInverse (Function.leftInverse_invFun s.injective)
  let y := u.symm.toRingHom.comp (x.val.codRestrict s.range h)
  have hy (c : R) : s (y c) = x.val c :=
    congrArg Subtype.val (u.apply_symm_apply (x.val.codRestrict s.range h c))
  have e : y.comp a = .id k := by
    apply RingHom.ext
    intro c
    apply s.injective
    exact (hy (a c)).trans (RingHom.congr_fun x.property c)
  exact ⟨⟨y,e⟩,Subtype.ext (RingHom.ext hy)⟩

theorem point_over_finite [IsAlgClosed k] {a : k →+* A} {b : A →+* R}
    (hb : b.Finite) (x : (Sch.spec (b.comp a)).pt s)
    (y : (Sch.spec a).pt (.id k)) (e : (Sch.spec a).map s rfl y = (Sch.specMap b rfl).app s x) :
    ∃ z : (Sch.spec (b.comp a)).pt (.id k), (Sch.spec (b.comp a)).map s rfl z = x := by
  have he : s.comp y.val = x.val.comp b := congrArg Subtype.val e
  apply point_of_range
  intro c
  obtain ⟨p,hp,hc⟩ := hb.to_isIntegral c
  apply (IsAlgClosed.splits (p.map y.val)).mem_range_of_isRoot (hp.map _).ne_zero
  change Polynomial.eval (x.val c) _ = _
  rw [eval_map,eval₂_map,he,← hom_eval₂]
  change x.val (eval₂ b c p) = 0
  rw [show eval₂ b c p = 0 from hc,map_zero]

def punctured (f : k[X]) : k →+* Localization.Away f :=
  (algebraMap k[X] (Localization.Away f)).comp (algebraMap k k[X])

theorem point_of_coordinate (f : k[X]) (x : (Sch.spec (punctured f)).pt s)
    (h : x.val (algebraMap k[X] (Localization.Away f) X) ∈ s.range) :
    ∃ y : (Sch.spec (punctured f)).pt (.id k), (Sch.spec (punctured f)).map s rfl y = x := by
  obtain ⟨c,hc⟩ := h
  let u := Polynomial.evalRingHom c
  have eq : s.comp u = x.val.comp (algebraMap k[X] (Localization.Away f)) := by
    apply Polynomial.ringHom_ext
    · intro d
      rw [RingHom.comp_apply,show u (C d) = d from eval_C]
      exact (RingHom.congr_fun x.property d).symm
    · rw [RingHom.comp_apply,show u X = c from eval_X]
      exact hc
  have hf : IsUnit (u f) := by
    rw [isUnit_iff_ne_zero,← map_ne_zero_iff s s.injective]
    rw [← RingHom.comp_apply,eq]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).map x.val).ne_zero
  let y : Localization.Away f →+* k := IsLocalization.Away.lift f hf
  have he : s.comp y = x.val := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro p
    exact (congrArg s (IsLocalization.Away.lift_eq f hf p)).trans (RingHom.congr_fun eq p)
  refine point_of_range x fun z => ⟨y z, RingHom.congr_fun he z⟩

end AbsoluteHodge.Bridge
