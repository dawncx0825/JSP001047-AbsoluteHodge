module
public import Bridge.Companion
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArtinSystem
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
public import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-! The invariant tensor with the permutation representation of a field.
Only the complex period of this tensor has to descend to the rationals. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix OAI.NumberTheory.Transcendence Groups Arith.Local MumfordTate
open scoped Kronecker

variable {n : Type} [DecidableEq n] [Fintype n] {X : Sys ⊥ n}
    {L : IntermediateField ℚ ℂ} [NumberField L] [DecidableEq (L →+* ℂ)]
    {A : Sys ⊥ (L →+* ℂ)} {d : (L →+* ℂ) → L}
    (ha : (periodEtale A).ArtinSystem d) (p : Nat.Primes)

include ha in
theorem permute_tensor (g : GL n ℂ) (w : n × (L →+* ℂ) → ℂ)
    (σ : GalC) (s : L →+* ℂ) (i : n) :
    (glTens (g, A.rho p (resBot σ))).val.mulVec w (i,σ.toRingHom.comp s) =
      (g.val *ᵥ fun j => w (j,s)) i := by
  rw [glTens_val, mulVec, dotProduct, Fintype.sum_prod_type]
  have e (j) : (A.rho p (resBot σ)).val (σ.toRingHom.comp s) j = if s = j then 1 else 0 := ha.rho p σ s j
  simp only [kronecker_apply, e, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

omit [DecidableEq (L →+* ℂ)] in
theorem lift_point (s : L →+* ℂ) :
    ∃ σ : GalC, σ.toRingHom.comp L.val.toRingHom = s := by
  obtain ⟨σ,hσ⟩ := Fields.exists_extend s.toRatAlgHom (Or.inl (by
    rw [trdeg_eq_zero]
    exact Cardinal.aleph0_pos))
  exact ⟨σ.toRingEquiv,RingHom.ext hσ⟩

variable (he : X.Etale) (u : n → ℚ)
    (hk : ∀ γ : GK ⊥, γ.val ∈ GK L →
      (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u = vecMap (algebraMap ℚ ℂ) u)

omit [DecidableEq (L →+* ℂ)] in
include he hk in
theorem indexed_orbit (w : GK ⊥ → n → ℚ)
    (hw : ∀ γ, (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u =
      vecMap (algebraMap ℚ ℂ) (w γ)) :
    ∃ v : n × (L →+* ℂ) → ℚ, ∀ σ : GalC, (fun i =>
      (algebraMap ℚ ℂ) (v (i,σ.toRingHom.comp L.val.toRingHom))) =
        (X.rho p (resBot σ)).val *ᵥ vecMap (algebraMap ℚ ℂ) u := by
  choose τ ht using (fun s : L →+* ℂ => lift_point s)
  refine ⟨fun z => w (resBot (τ z.2)) z.1,fun σ => ?_⟩
  let s := σ.toRingHom.comp L.val.toRingHom
  let a := τ s
  have fix : Fixes (a⁻¹ * σ) L := by
    intro x
    change a.symm (σ x) = x
    rw [show σ x = a x from (DFunLike.congr_fun (ht s) x).symm, a.symm_apply_apply]
  have mem : (resBot a)⁻¹ * resBot σ = resBot (a⁻¹ * σ) := by
    apply Subtype.ext
    simp
  have h := hk ((resBot a)⁻¹ * resBot σ) (by rw [mem];exact fix.galCRes_mem)
  have hh := congrArg (fun x => (X.rho p (resBot a)).val *ᵥ x) h
  simp only [mulVec_mulVec,← Units.val_mul, ← he.map_mul, mul_inv_cancel_left] at hh
  exact ((hw (resBot a)).symm.trans hh.symm)

variable (v : n × (L →+* ℂ) → ℚ)
    (hv : ∀ σ : GalC, (fun i => algebraMap ℚ ℂ (v (i,σ.toRingHom.comp L.val.toRingHom))) =
        (X.rho p (resBot σ)).val *ᵥ vecMap (algebraMap ℚ ℂ) u)

include ha he hv in
theorem invariant_tensor (γ : GK ⊥) :
    ((X.tens A).rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) v =
      vecMap (algebraMap ℚ ℂ) v := by
  obtain ⟨σ,rfl⟩ := resBot_surjective γ
  funext ⟨i,t⟩
  obtain ⟨τ,hτ⟩ := lift_point (σ.symm.toRingHom.comp t)
  have et : σ.toRingHom.comp (τ.toRingHom.comp L.val.toRingHom) = t := by
    rw [hτ]
    ext x
    exact σ.apply_symm_apply _
  rw [← et]
  change (glTens (X.rho p (resBot σ), A.rho p (resBot σ))).val.mulVec
    (vecMap (algebraMap ℚ ℂ) v) _ = _
  rw [permute_tensor ha]
  change ((X.rho p (resBot σ)).val *ᵥ (fun j =>
    algebraMap ℚ ℂ (v (j,τ.toRingHom.comp L.val.toRingHom)))) i = _
  rw [hv τ,mulVec_mulVec,← Units.val_mul,← he.map_mul]
  have prod : resBot σ * resBot τ = resBot (σ * τ) := by apply Subtype.ext; simp
  rw [prod]
  exact (congrFun (hv (σ * τ)) i).symm

/-- The fragment of fixed vector comparison used below. -/
def RationalPeriods (T : Sys ⊥ n) (q : Nat.Primes) : Prop :=
  ∀ w : n → ℚ, (∀ γ, (T.rho q γ).val *ᵥ vecMap (algebraMap ℚ ℂ) w =
    vecMap (algebraMap ℚ ℂ) w) →
    IsRationalPoint ℚ (T.P.val *ᵥ vecMap (algebraMap ℚ ℂ) w)

theorem rationalPeriods_of_fixed (h : X.FixedVectorLemma) :
    RationalPeriods X p :=
  fun w hw => (h p _ (isRationalPoint_vecMap w) hw).1

theorem jump_of_period (hr : IsRationalPoint ℚ (X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) u))
    (σ : GalC) : (X.jump σ).val *ᵥ vecMap (algebraMap ℚ ℂ) u =
      vecMap (algebraMap ℚ ℂ) u := by
  have h : vecMap σ.toRingHom (X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) u) =
      X.P.val *ᵥ vecMap (algebraMap ℚ ℂ) u := hr σ (.rat _)
  rw [vecMap_mulVec,vecMap_vecMap,
    Subsingleton.elim (σ.toRingHom.comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)] at h
  change (twist σ X.P).val *ᵥ _ = _ at h
  rw [RSys.jump,Units.val_mul,← mulVec_mulVec,h,mulVec_mulVec,Units.inv_mul,one_mulVec]

include ha he hv in
theorem tensor_transport (hb : RationalPeriods (X.tens A) p) (σ : GalC) :
    (X.jump σ).val *ᵥ vecMap (algebraMap ℚ ℂ) u =
      (X.rho p (resBot σ)).val *ᵥ vecMap (algebraMap ℚ ℂ) u := by
  have hr := hb v (invariant_tensor ha p he u v hv)
  have h := jump_of_period v hr σ
  have hj : A.jump σ = A.rho p (resBot σ) := ha.jump p σ
  rw [RSys.tens_jump, hj] at h
  have h1 : resBot 1 = 1 := by apply Subtype.ext; simp
  have h0 := hv 1
  rw [h1,he.map_one,Units.val_one,one_mulVec] at h0
  funext i
  have e := congrFun h (i,σ.toRingHom.comp L.val.toRingHom)
  rw [permute_tensor ha] at e
  have eq : (fun j => vecMap (algebraMap ℚ ℂ) v (j,L.val.toRingHom)) =
      vecMap (algebraMap ℚ ℂ) u := h0
  rw [eq] at e
  exact e.trans (congrFun (hv σ) i)

include ha he hk in
theorem artin_transport (hae : A.Etale) (hc : (X.sum A).CommonEt)
    (hb : RationalPeriods (X.tens A) p) :
    ∃ w : GK ⊥ → n → ℚ, (∀ q γ,
      (X.rho q γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u = vecMap (algebraMap ℚ ℂ) (w γ)) ∧
      ∀ σ : GalC, (X.jump σ).val *ᵥ vecMap (algebraMap ℚ ℂ) u =
        vecMap (algebraMap ℚ ℂ) (w (resBot σ)) := by
  have hart : (periodEtale A).ArtinFor L := ha.artinFor (s := L.val.toRingHom)
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  obtain ⟨w,hw⟩ := companion_rational he hae hart hc p u hk
  obtain ⟨v,hv⟩ := indexed_orbit p he u hk w (hw p)
  exact ⟨w,hw,fun σ => (tensor_transport ha p he u v hv hb σ).trans (hw p _)⟩

end AbsoluteHodge.Bridge
