module

public import AbsoluteHodge.Source
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
public import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB

/-! Simultaneous transport under an actual morphism along a field extension. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge
open AlgebraicGeometry OAI.NumberTheory.Transcendence Cardinal

variable {K k : Type} [Field K] [Field k] [Algebra ℚ K] [Algebra ℚ k]
  {X : SchFT K} {Y : SchFT k} {u : K →ₐ[ℚ] k}
  (f : Cell.Along (Cell.single Y) (Cell.single X) (Sp.map u.toRingHom))
  (p : ℕ)

local notation "a" => (2 * (p : ℤ))

def restrictB (t : k →ₐ[ℚ] ℂ) :
    Betti (Cell.single X) a (t.comp u) →ₗ[ℚ] Betti (Cell.single Y) a t :=
  f.pullB ℚ a (Geo.hol_pt_comp (show t.toRingHom.comp u.toRingHom =
    (t.comp u).toRingHom from rfl))

theorem period_restrict [Geo.Comparison] (t : k →ₐ[ℚ] ℂ)
    (v : Betti (Cell.single X) a (t.comp u)) (d : (Cell.single X).HD a)
    (h : (Cell.single X).period (t.comp u).toRingHom a d =
      twisted (Cell.single X) a p (t.comp u) v) :
    (Cell.single Y).period t.toRingHom a (f.pullD a d) =
      twisted (Cell.single Y) a p t (restrictB f p t v) := by
  have e : t.toRingHom.comp u.toRingHom = (t.comp u).toRingHom := rfl
  rw [f.period_pullD a e, h]
  unfold twisted restrictB
  rw [map_smul, ← Cell.coeffB_algebraMap, ← Cell.coeffB_algebraMap,
    Cell.Along.coeffB_pullB]

variable [IsAlgClosed K] [IsAlgClosed k] [ArtinKit]

local instance (l : Nat.Primes) : Fact (Nat.Prime l.val) := ⟨l.property⟩

theorem etale_restrict (t : k →ₐ[ℚ] ℂ)
    (v : Betti (Cell.single X) a (t.comp u)) (l : Nat.Primes) :
    etale (Cell.single Y) a t (restrictB f p t v) l =
      f.pullET l a (etale (Cell.single X) a (t.comp u) v l) :=
  f.BET_pullB l a _ v

theorem paired_restrict [Geo.Comparison] (ht : Algebra.trdeg ℚ k < ℵ₀)
    (i : k →ₐ[ℚ] ℂ) (v : Betti (Cell.single X) a (i.comp u))
    (hv : Hodge Y p i (restrictB f p i v))
    (h : Paired (Cell.single X) a p (Hodge X p) (i.comp u) v) :
    Paired (Cell.single Y) a p (Hodge Y p) i (restrictB f p i v) := by
  let : Cell.Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  obtain ⟨d,hd,_,hc⟩ := h
  have hi := period_restrict f p i v d hd
  refine ⟨f.pullD a d, hi, common_integral_lift (Cell.single Y) _ a _, ?_⟩
  intro t
  obtain ⟨w,⟨_,hw,he⟩,_⟩ := hc (t.comp u)
  have ht' := period_restrict f p t w d hw
  have hs (σ : ℂ ≃ₐ[ℚ] ℂ) (e : σ.toAlgHom.comp i = t) (l : Nat.Primes) :
      etale (Cell.single Y) a t (restrictB f p t w) l =
        twistFactor l p σ.toRingEquiv • etale (Cell.single Y) a i (restrictB f p i v) l := by
    have e' : σ.toAlgHom.comp (i.comp u) = t.comp u := congrArg (fun g => g.comp u) e
    rw [etale_restrict, etale_restrict, he σ e', map_smul]
  refine ⟨_,⟨hodge_of_period hv hi ht',ht',hs⟩,?_⟩
  intro z hz
  obtain ⟨σ,e⟩ := extend_embedding ht i t
  let l : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact BET_injective (Cell.single Y) _ a l ((hz.2.2 σ e l).trans (hs σ e l).symm)

end AbsoluteHodge
