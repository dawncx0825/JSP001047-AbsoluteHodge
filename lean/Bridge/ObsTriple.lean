module
public import Bridge.DefectTransport

/-! The Lefschetz triple restricted to harmonic cohomology. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ObsGeom
open OAI.NumberTheory.BirchSwinnertonDyer BSD Common Plate VK
open Module AbsoluteHodge.Polar
open scoped Common.Analytic

section
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {e f h : End ℂ M} {l g k : End ℂ N}

theorem nil_restrict (t : IsNilpotent e) (j : N →ₗ[ℂ] M) (hj : Function.Injective j)
    (he : ∀ x, j (l x) = e (j x)) : IsNilpotent l := by
  obtain ⟨n,hn⟩ := t
  have m (r : ℕ) (x : N) : j ((l^r) x) = (e^r) (j x) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,he,ih]
  refine ⟨n,LinearMap.ext fun x => hj ?_⟩
  rw [m,hn,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem triple_restrict (t : Triple e f h) (j : N →ₗ[ℂ] M) (hj : Function.Injective j)
    (he : ∀ x, j (l x) = e (j x)) (hf : ∀ x, j (g x) = f (j x))
    (hh : ∀ x, j (k x) = h (j x)) : Triple l g k := by
  refine ⟨?_,?_,?_,nil_restrict t.nil_e j hj he,nil_restrict t.nil_f j hj hf⟩
  · refine LinearMap.ext fun x => hj ?_
    simp only [LinearMap.sub_apply,Module.End.mul_apply,map_sub,he,hf,hh]
    exact DFunLike.congr_fun t.ef (j x)
  · refine LinearMap.ext fun x => hj ?_
    simp only [LinearMap.sub_apply,Module.End.mul_apply,map_sub,he,hh,LinearMap.smul_apply,map_smul]
    exact DFunLike.congr_fun t.he (j x)
  · refine LinearMap.ext fun x => hj ?_
    simp only [LinearMap.sub_apply,Module.End.mul_apply,map_sub,hf,hh,LinearMap.smul_apply,map_smul]
    exact DFunLike.congr_fun t.hf (j x)
end

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    {C : Scene X} (g : Kahler C) {d : ℤ} (hd : ∀ x, (C.cdim x : ℤ) = d)

theorem cohom_triple :
    ∃ e f h : End ℂ C.dR.H, Triple e f h ∧ (∀ x, e x = g.LHom.H x) ∧
      (∀ i x, C.dR.H.Deg i x → h x = ((i:ℂ) - d) • x) ∧
      (∀ x, weyl e f x = harmonicWeyl g hd x) := by
  let j := g.rep_linear.map
  let r := harmonicClass g
  let e := r ∘ₗ g.L ∘ₗ j
  let f := r ∘ₗ g.lam ∘ₗ j
  let h := r ∘ₗ g.level ∘ₗ j
  have hj (x) : g.pkg.p (g.rep x) = g.rep x := (g.pkg.harmonic _).mp (g.harmonic_rep x)
  have he (x) : j (e x) = g.L (j x) := by
    change g.rep (harmonicClass g (g.L (g.rep x))) = _
    rw [rep_harmonicClass,g.pkg.p_L,hj]; rfl
  have hf (x) : j (f x) = g.lam (j x) := by
    change g.rep (harmonicClass g (g.lam (g.rep x))) = _
    rw [rep_harmonicClass,projector_lam g hd,hj]; rfl
  have hh (x) : j (h x) = g.level (j x) := by
    change g.rep (harmonicClass g (g.level (g.rep x))) = _
    rw [rep_harmonicClass,projector_level g hd,hj]; rfl
  have t := triple_restrict g.triple j g.rep_injective he hf hh
  refine ⟨e,f,h,t,?_,?_,?_⟩
  · intro x
    change harmonicClass g (g.L (g.rep x)) = _
    rw [harmonicClass_L,harmonicClass_rep]
  · intro i x hx
    apply g.rep_injective
    exact (hh x).trans ((level_of_degree g hd (g.deg_rep_iff.mpr hx)).trans
      (j.map_smul _ _).symm)
  · intro x
    apply g.rep_injective
    rw [rep_harmonicWeyl]
    exact natural_weyl t.nil_e t.nil_f g.triple.nil_e g.triple.nil_f j he hf x

end AbsoluteHodge.Bridge.ObsGeom
