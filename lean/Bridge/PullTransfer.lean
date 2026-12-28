module
public import Bridge.CommonTransfer
public import Bridge.PeriodRead
public import Bridge.EtaleRead

/-! A pullback of a Hodge class from a smooth projective scheme over
the rationals. Neither finite orbit nor support assumptions are needed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix AlgebraicGeometry OAI.NumberTheory.Transcendence Groups Arith.Local MumfordTate Cardinal

variable {geo : GeoPred} {T : Sys ⊥ Unit} {n : Type} [Fintype n] [DecidableEq n]
    {X : Sys ⊥ n} (h : ComparisonInputs geo T) (hx : geo ⊥ X)
    {k : Type} [Field k] [Algebra ℚ k] [IsAlgClosed k]

omit [Fintype n] [DecidableEq n] in
theorem period_field (i : k →ₐ[ℚ] ℂ) (z : n → ℂ) (y : GK ⊥ → n → ℂ)
    (hz : ∀ σ : GalC, σ ∘ z = y (resBot σ)) :
    ∃ c : n → k, i ∘ c = z ∧
      ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (σ.toAlgHom.comp i) ∘ c = y (resBot σ.toRingEquiv) := by
  have fix (σ : ℂ ≃ₐ[ℚ] ℂ) (hi : σ.toAlgHom.comp i = i) : σ ∘ z = z := by
    have eq : resBot σ.toRingEquiv = resBot 1 := Subtype.ext (same_restriction
      (i := i) (σ := σ.toRingEquiv) (τ := 1) (congrArg AlgHom.toRingHom hi))
    exact (hz σ.toRingEquiv).trans ((congrArg y eq).trans (hz 1).symm)
  obtain ⟨c,hc,_⟩ := descend_column i z fix
  refine ⟨c,hc,fun σ => ?_⟩
  change σ ∘ (i ∘ c) = _
  rw [hc]
  exact hz σ.toRingEquiv

local notation "sQ" => (Algebra.ofId ℚ ℂ)
variable (Y : SchFT ℚ) (j : ℕ)
local notation "a" => (2*(j:ℤ))
local notation "C" => Cell.single Y

def pullQ {Z : SchFT k} (f : Cell.Along (Cell.single Z) (C) (Sp.map (algebraMap ℚ k)))
    (i : k →ₐ[ℚ] ℂ) : Betti (C) a sQ →ₗ[ℚ] Betti (Cell.single Z) a i :=
  f.pullB ℚ a (Geo.hol_pt_comp (Subsingleton.elim
    (i.toRingHom.comp (algebraMap ℚ k)) (sQ).toRingHom))

include h hx in
theorem paired_of_pullQ_finite
    (r : (C).Frames (sQ).toRingHom a n) (hr : ReadsTwist Y j r X)
    (hP : X.P.val = (2 * Real.pi * Complex.I)^j • r.period.val)
    (v : Betti (C) a sQ) (hf : (Set.range fun γ =>
      (X.rho ⟨2,Nat.prime_two⟩ γ).val *ᵥ vecMap (algebraMap ℚ ℂ) (r.b.equivFun v)).Finite)
    (ht : Algebra.trdeg ℚ k < ℵ₀) (Z : SchFT k)
    (f : Cell.Along (Cell.single Z) (C) (Sp.map (algebraMap ℚ k))) (i : k →ₐ[ℚ] ℂ)
    (hZ : Hodge Z j i (pullQ Y j f i v)) :
    Paired (Cell.single Z) a j (Hodge Z j) i (pullQ Y j f i v) := by
  let : Geo.HodgeComparison := Geo.HodgeComparison.assembled
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  let : ArtinKit := ArtinKit.assembled
  obtain ⟨w,hw,hz⟩ := transfer_finite h hx _ hf
  obtain ⟨c,hc,hσ⟩ := period_field i _ (fun γ => X.P.val *ᵥ
    vecMap (algebraMap ℚ ℂ) (w γ)) hz
  have hi := read_period_pull Y j r X hP v Z f i c hc
  refine ⟨_,hi,common_integral_lift (Cell.single Z) _ _ _,fun t => ?_⟩
  obtain ⟨σ,rfl⟩ := extend_embedding ht i t
  let y := r.b.equivFun.symm (w (resBot σ.toRingEquiv))
  have hy : r.b.equivFun y = w (resBot σ.toRingEquiv) := r.b.equivFun.apply_symm_apply _
  have hd := read_period_pull Y j r X hP y Z f (σ.toAlgHom.comp i) c (by rw [hy]; exact hσ σ)
  have hb (τ : ℂ ≃ₐ[ℚ] ℂ) (e : τ.toAlgHom.comp i = σ.toAlgHom.comp i) (q : Nat.Primes) :
      etale (Cell.single Z) a _ (pullQ Y j f (σ.toAlgHom.comp i) y) q =
      twistFactor q j τ.toRingEquiv • etale (Cell.single Z) a i (pullQ Y j f i v) q := by
    have eq : resBot τ.toRingEquiv = resBot σ.toRingEquiv := Subtype.ext
      (same_restriction (i := i) (σ := τ.toRingEquiv) (τ := σ.toRingEquiv)
        (congrArg AlgHom.toRingHom e))
    exact etale_read Y j r X hr (h.etale X hx) f i _ τ e q v y (by rw [hy,eq,hw])
  refine ⟨_,⟨hodge_of_period hZ hi hd,hd,hb⟩,?_⟩
  intro z hz'
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact BET_injective (Cell.single Z) _ a q ((hz'.2.2 σ rfl q).trans (hb σ rfl q).symm)

include h hx in
theorem paired_of_pullQ (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (r : (C).Frames (sQ).toRingHom a n) (hr : ReadsTwist Y j r X)
    (hP : X.P.val = (2 * Real.pi * Complex.I)^j • r.period.val)
    (v : Betti (C) a sQ) (hv : Hodge Y j sQ v)
    (ht : Algebra.trdeg ℚ k < ℵ₀) (Z : SchFT k)
    (f : Cell.Along (Cell.single Z) (C) (Sp.map (algebraMap ℚ k))) (i : k →ₐ[ℚ] ℂ)
    (hZ : Hodge Z j i (pullQ Y j f i v)) :
    Paired (Cell.single Z) a j (Hodge Z j) i (pullQ Y j f i v) := by
  exact paired_of_pullQ_finite h hx Y j r hr hP v
    (hodge_range_finite Y j r X hr hs hp v hv) ht Z f i hZ

/-- Only the two frame identities that are actually used. -/
def ReadsSchemes (g : GeoPred) : Prop :=
  ∀ Y : SchFT ℚ, Smooth Y.π → IsProjective Y.π → ∀ j : ℕ,
    ∃ (m : ℕ) (r : (Cell.single Y).Frames (sQ).toRingHom (2*(j:ℤ)) (Fin m))
      (S : Sys ⊥ (Fin m)), g ⊥ S ∧ ReadsTwist Y j r S ∧
        S.P.val = (2 * Real.pi * Complex.I)^j • r.period.val

/-- The remaining geometric lifting question only over the algebraic numbers. -/
def RationalLifts : Prop :=
  ∀ Z : SchFT qbar, Smooth Z.π → IsProjective Z.π → ∀ (j : ℕ)
    (i : qbar →ₐ[ℚ] ℂ) (v : Betti (Cell.single Z) (2*(j:ℤ)) i), Hodge Z j i v →
    ∃ Y : SchFT ℚ, Smooth Y.π ∧ IsProjective Y.π ∧
      ∃ (f : Cell.Along (Cell.single Z) (Cell.single Y) (Sp.map (algebraMap ℚ qbar)))
        (u : Betti (Cell.single Y) (2*(j:ℤ)) sQ), Hodge Y j sQ u ∧ pullQ Y j f i u = v

include h in
theorem algebraic_of_rational_lifts (reads : ReadsSchemes geo) (hl : RationalLifts) :
    AlgebraicCase := by
  intro Z hs hp j i v hv
  obtain ⟨Y,hY,hP,f,u,hu,rfl⟩ := hl Z hs hp j i v hv
  obtain ⟨m,r,S,hS,hr,hmat⟩ := reads Y hY hP j
  exact paired_of_pullQ h hS Y j hY hP r hr hmat u hu
    ((trdeg_eq_zero_iff.mpr inferInstance).trans_lt aleph0_pos) Z f i hv

include h in
theorem target_of_comparison (reads : ReadsSchemes geo) (hl : RationalLifts)
    (hg : HasLifts) : JSP001047 :=
  (target_of_lifts hg).mpr (algebraic_of_rational_lifts h reads hl)

end AbsoluteHodge.Bridge
