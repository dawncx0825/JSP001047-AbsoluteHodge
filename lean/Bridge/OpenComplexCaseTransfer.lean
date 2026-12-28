module
public import Geometry.Along
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps

/-! Pull the full paired assertion through a Cartesian square. Uniqueness
uses the de Rham equality, so the target field can have arbitrary
transcendence degree and its self-embeddings need not be surjective. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.ComplexCase
open AlgebraicGeometry OAI.NumberTheory.Transcendence
set_option maxHeartbeats 900000
variable {K k : Type} [Field K] [Field k] [Algebra ℚ K] [Algebra ℚ k]
  {X : SchFT K} {Y : SchFT k} {u : K →ₐ[ℚ] k}
  (f : Cell.Along (Cell.single Y) (Cell.single X) (Sp.map u.toRingHom))
  (p : ℕ)
local notation "a" => (2 * (p : ℤ))

theorem hodge_lift [Geo.Mixed] (cart : f.IsCart)
    (t : k →ₐ[ℚ] ℂ) (v : Betti (Cell.single Y) a t) (hv : Hodge Y p t v) :
    ∃ w : Betti (Cell.single X) a (t.comp u), Hodge X p (t.comp u) w ∧
      restrictB f p t w = v := by
  have e : t.toRingHom.comp u.toRingHom = (t.comp u).toRingHom := rfl
  obtain ⟨w,hw⟩ := (cart.bijective_pullB ℚ a (Geo.hol_pt_comp e)).surjective v
  refine ⟨w,?_,hw⟩
  let g := f.pullB ℂ a (Geo.hol_pt_comp e)
  let z := (Cell.single X).castB (Sp.pt (t.comp u).toRingHom) a ℚ ℂ w
  have eq : g z = (Cell.single Y).castB (Sp.pt t.toRingHom) a ℚ ℂ v := by
    unfold g z
    rw [← hw,← Cell.coeffB_algebraMap,← Cell.coeffB_algebraMap,Cell.Along.coeffB_pullB]
  have h : g z ∈ ((Cell.single X).F (t.comp u).toRingHom a p).map g := by
    rw [(f.mapsHodge_pullB a e).map_F]
    exact ⟨⟨z,rfl⟩,eq.symm ▸ hv⟩
  obtain ⟨x,hx,ex⟩ := h
  have ee : x = z := (cart.bijective_pullB ℂ a (Geo.hol_pt_comp e)).injective ex
  rw [ee] at hx
  exact hx

variable [IsAlgClosed K] [IsAlgClosed k] [ArtinKit]
local instance (l : Nat.Primes) : Fact (Nat.Prime l.val) := ⟨l.property⟩

theorem paired_pull [Geo.Comparison] (i : k →ₐ[ℚ] ℂ)
    (v : Betti (Cell.single X) a (i.comp u))
    (hv : Hodge Y p i (restrictB f p i v))
    (h : Paired (Cell.single X) a p (Hodge X p) (i.comp u) v) :
    Paired (Cell.single Y) a p (Hodge Y p) i (restrictB f p i v) := by
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  obtain ⟨d,hd,_,hc⟩ := h
  have hi := period_restrict f p i v d hd
  refine ⟨f.pullD a d, hi, common_integral_lift (Cell.single Y) _ a _, ?_⟩
  intro t
  obtain ⟨w,⟨_,hw,he⟩,_⟩ := hc (t.comp u)
  have ht := period_restrict f p t w d hw
  refine ⟨_,⟨hodge_of_period hv hi ht,ht,?_⟩,?_⟩
  · intro σ e l
    have e' : σ.toAlgHom.comp (i.comp u) = t.comp u := congrArg (fun g => g.comp u) e
    rw [etale_restrict,etale_restrict,he σ e',map_smul]
  · intro z hz
    apply (Cell.single Y).castB_injective (Sp.pt t.toRingHom) a ℚ ℂ
    have eq := hz.2.1.symm.trans ht
    unfold twisted at eq
    have ne := pow_ne_zero p Complex.two_pi_I_ne_zero
    have e := congrArg (fun y => ((2 * Real.pi * Complex.I) ^ p)⁻¹ • y) eq
    rwa [inv_smul_smul₀ ne,inv_smul_smul₀ ne] at e

#print axioms hodge_lift
#print axioms paired_pull
end AbsoluteHodge.Bridge.ComplexCase
