module
public import Bridge.CuspMetricMap
public import Bridge.CuspMetricChecks
/-! A single bound on every marked fibre, in particular on the pencil's
primitive quotient. No comparison of two chosen polarizations is assumed. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Shore
open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open IteratedPeriods IteratedPeriods.Monodromy MumfordTate.Spec
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {F : Filtration I} {G : Filtration J} {P : Pairing I} {Q : Pairing J}
    {D : Matrix J I ℂ} {w : ℤ}

theorem intertwine_of_flags (p : Antipodal P w F) (q : Antipodal Q w G)
    (real : ∀ x, D *ᵥ star x = star (D *ᵥ x))
    (flags : ∀ a, ∀ x ∈ F a, D *ᵥ x ∈ G a) :
    D * P.C F = Q.C G * D := by
  apply Matrix.mulVec_injective
  funext x
  conv_lhs => rw [←one_mulVec x,←p.1.sum_gr,sum_mulVec]
  conv_rhs => rw [←one_mulVec x,←p.1.sum_gr,sum_mulVec]
  simp only [mulVec_sum]
  apply Finset.sum_congr rfl
  intro a _
  have g := (p.1.proj_gr a).mem x
  let v := P.gr F a *ᵥ x
  have c : star v ∈ F (w - (a+1) + 1) := (p.2 (a+1) v).mpr g.2
  have k : D *ᵥ v ∈ q.1.flag.grade a := by
    refine ⟨flags a v g.1,?_⟩
    exact (q.2 (a+1) _).mp ((real v) ▸ flags _ _ c)
  have h₁ : P.C F *ᵥ v = (-1:ℂ)^a • v := by
    unfold v
    rw [mulVec_mulVec,p.1.C_mul_gr,smul_mulVec]
  have h₂ : Q.C G *ᵥ D *ᵥ v = (-1:ℂ)^a • (D *ᵥ v) := by
    rw [←(q.1.proj_gr a).fix _ k,mulVec_mulVec,q.1.C_mul_gr,smul_mulVec]
  change (D * P.C F) *ᵥ v = (Q.C G * D) *ᵥ v
  rw [←mulVec_mulVec,←mulVec_mulVec,h₁,h₂,mulVec_smul]

variable {p : ℕ} [Fact p.Prime] {H : Hall}
    {X : HodgeSystem p H I} {Y : HodgeSystem p H J}

theorem uniform_hodge_bound (hx : X.IntegralVariation w)
    (hy : Y.IntegralVariation w) (d : X.Map Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x,
      hy.polar.choose.lengthSq (Y.fiber t).F (d.β.map (algebraMap ℚ ℂ) *ᵥ x) ≤
      C * hx.polar.choose.lengthSq (X.fiber t).F x := by
  let R := hx.polar.choose
  let S := hy.polar.choose
  let A := d.β.map (algebraMap ℚ ℂ)
  let c := (trace (A * (R.Q⁻¹ * Aᴴ * S.Q))).re
  refine ⟨max 1 c,lt_of_lt_of_le one_pos (le_max_left ..),fun t x => ?_⟩
  have a := hx.polar.choose_spec.anti t
  have b := hy.polar.choose_spec.anti t
  have inter : A * R.C (X.fiber t).F = S.C (Y.fiber t).F * A := by
    apply intertwine_of_flags a b
    · intro u
      ext i
      simp [A,mulVec,dotProduct]
    · intro j u hu
      exact (((d.morph t).strictF j).le.trans inf_le_right) ⟨u,hu,rfl⟩
  exact (metric_of_weil_map a.1 b.1 inter x).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

#print axioms intertwine_of_flags
#print axioms uniform_hodge_bound
end AbsoluteHodge.Bridge.Disk.Shore
