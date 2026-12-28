module
public import AbsoluteHodge.Trace
public import OAI.NumberTheory.Transcendence.Fields.TopAuto
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

/-! An Artin companion separates the translates of a vector. Common
monodromy for one direct sum suffices for pointwise rationality. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Matrix OAI.NumberTheory.Transcendence
open Groups Arith.Local MumfordTate

/-- Auxiliary system keeping only the two data used to distinguish
embeddings. The geometric system itself is unchanged in the direct
sum and tensor product. No geometricity claim is made for this object. -/
def periodEtale {m : Type} [DecidableEq m] [Fintype m] (A : Sys ⊥ m) : Sys ⊥ m where
  P := A.P
  T
    | .et p γ => A.rho p γ
    | _ => 1

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : Sys ⊥ n} {A : Sys ⊥ m} {L : IntermediateField ℚ ℂ}
    (he : X.Etale) (ha : A.Etale) (hart : (periodEtale A).ArtinFor L)
    (hc : (X.sum A).CommonEt) (p : Nat.Primes) (u : n → ℚ)
    (hk : ∀ γ : GK ⊥, γ.val ∈ GK L →
      (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u = vecMap (algebraMap ℚ ℂ) u)

include he ha hart hk in
theorem companion_kernel {x : GL n ℂ} {a : GL m ℂ}
    (h : glSum (x,a) ∈ (X.sum A).etGroup p) (e : a = 1) :
    x.val *ᵥ vecMap (algebraMap ℚ ℂ) u = vecMap (algebraMap ℚ ℂ) u := by
  let r := (he.rhoHom p).prod (ha.rhoHom p)
  have joint : (x,a) ∈ zClosure (Set.range r) := by
    change (x,a) ∈ zClosure (r.range : Set _)
    rw [← coe_zSubgroupClosure r.range]
    apply (Subgroup.mem_map_iff_mem (f := glSum) glSum_injective).mp
    rw [regular_glSum.map_zSubgroupClosure]
    change _ ∈ zSubgroupClosure (_ '' Set.range r)
    rw [← Set.range_comp]
    exact h
  let v := vecMap (algebraMap ℚ ℂ) u
  let S := Set.range (A.rho p) \ {1}
  have hs : S.Finite := (hart.finite p).subset Set.sdiff_subset
  have reg : Regular (fun g : GL n ℂ × GL m ℂ => g.1.val *ᵥ v) :=
    regular_fst.units_val.matrix_mulVec regular_const
  refine Or.resolve_right (zClosure_minimal (Set.range_subset_iff.mpr ?_)
    ((reg.zClosed_eq (regular_const (y := v))).union
      ((zClosed_of_finite hs).preimage regular_snd)) joint) (fun hne => hne.2 e)
  intro γ
  by_cases eq : A.rho p γ = 1
  · exact .inl (hk γ (hart.mem_GK _ γ eq))
  · exact .inr ⟨⟨γ,rfl⟩,eq⟩

include he ha hart hk in
theorem companion_eq {x y : GL n ℂ} {a : GL m ℂ}
    (hx : glSum (x,a) ∈ (X.sum A).etGroup p)
    (hy : glSum (y,a) ∈ (X.sum A).etGroup p) :
    x.val *ᵥ vecMap (algebraMap ℚ ℂ) u = y.val *ᵥ vecMap (algebraMap ℚ ℂ) u := by
  have h := ((X.sum A).etGroup p).mul_mem (((X.sum A).etGroup p).inv_mem hy) hx
  rw [← map_inv,← map_mul] at h
  have heq := companion_kernel he ha hart p u hk (x := y⁻¹*x) (a := a⁻¹*a) h (inv_mul_cancel _)
  have h' := congrArg (fun w => y.val *ᵥ w) heq
  simp only [mulVec_mulVec,← Units.val_mul, mul_inv_cancel_left] at h'
  exact h'

include he ha hart hk hc in
theorem companion_rational :
    ∃ w : GK ⊥ → n → ℚ, ∀ q γ,
      (X.rho q γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u = vecMap (algebraMap ℚ ℂ) (w γ) := by
  obtain ⟨H,hd,hc⟩ := hc
  have mem (q γ) : glSum (X.rho q γ,A.rho q γ) ∈ (X.sum A).etGroup p := by
    rw [hc,← hc q]
    exact (X.sum A).rho_mem_etGroup q γ
  have rat (γ : GK ⊥) :
      ∃ w : n → ℚ, (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u = vecMap (algebraMap ℚ ℂ) w := by
    let v := (X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u
    have fix (σ : GalC) : σ ∘ v = v := by
      have h := mem p γ
      rw [hc] at h
      have ht := hd σ (.rat _) h
      have hr : twist σ (A.rho p γ) = A.rho p γ := hart.rat p γ σ (.rat _)
      rw [twist_glSum, hr, ← hc p] at ht
      change vecMap σ.toRingHom ((X.rho p γ).val *ᵥ vecMap (algebraMap ℚ ℂ) u) = _
      rw [vecMap_mulVec,vecMap_vecMap,Subsingleton.elim
        (σ.toRingHom.comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)]
      exact companion_eq he ha hart p u hk ht (mem p γ)
    have hq (i : n) : ∃ q : ℚ, algebraMap ℚ ℂ q = v i :=
      (complex_fixed_iff _).mp (fun σ => congrFun (fix σ.toRingEquiv) i)
    obtain ⟨q,hq⟩ := Classical.axiomOfChoice hq
    exact ⟨q,(funext hq).symm⟩
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice rat
  refine ⟨w,fun q γ => Eq.trans ?_ (hw γ)⟩
  obtain ⟨σ,hσ⟩ := galRes_surjective γ.val
  have e : resBot σ.toRingEquiv = γ := Subtype.ext hσ
  have eq : A.rho q γ = A.rho p γ := by
    rw [← e]
    exact (hart.jump q σ.toRingEquiv).symm.trans (hart.jump p σ.toRingEquiv)
  have h := mem q γ
  rw [eq] at h
  exact companion_eq he ha hart p u hk h (mem p γ)

end AbsoluteHodge.Bridge
