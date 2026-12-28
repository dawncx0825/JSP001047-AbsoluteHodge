module
public import Bridge.SeedTwist
public import Bridge.OrbitMinorBasisCert

/-! Transport the dual certificate through an effective shift, then read
off the small integral marking on the original quotient. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge
open Filter Matrix Module OAI.NumberTheory.Transcendence AbsoluteHodge.Isolate
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.MarkedSystems
open PeriodBounds.ArithmeticOrbits PeriodBounds.SchwarzBounds OrbitMinor
attribute [local instance] binary
variable {W : Hall} {σ ι : Type} [Fintype σ] [Fintype ι] {g : ι → W.A}
    {idx : σ → ι} {c : ℕ → Couple W g idx} {k : Stage} {γ α : ℝ}
    {I : Type} [Fintype I] [DecidableEq I]

theorem dual_twist_link {τ ρ : W.Anchor →* GL I ℤ_[2]} (ht : UnitTwist τ ρ)
    (Z : ℕ → Hall) (f : ∀ n, Pass (Z n) W) :
    Linked atTop true (fun n => arithmetic τ (f n))
      (fun n => dualGroup (arithmetic ρ (f n))) := by
  refine ⟨1,1,mul_one _,mul_one _,?_⟩
  apply Eventually.of_forall
  intro n
  have agree (a : (Z n).Anchor) : ∃ t : ℚ_[2], ‖t‖ = 1 ∧
      (contragredient I (reach ρ (f n) a)).val = t • ((reach τ (f n) a)⁻¹).valᵀ := by
    obtain ⟨t,hn,he⟩ := ht (pullAnchor (f n) (a⁻¹))
    refine ⟨t,hn,?_⟩
    change ((reachHom (f n) ρ a)⁻¹).valᵀ = t • ((reachHom (f n) τ a)⁻¹).valᵀ
    rw [← map_inv,← map_inv]
    exact (congrArg Matrix.transpose he).trans (Matrix.transpose_smul _ _)
  dsimp only
  rw [Matrix.map_one _ (by simp) (by simp)]
  constructor
  · intro u hu
    obtain ⟨a,rfl⟩ := (mem_arithmetic _ _).mp hu
    obtain ⟨t,ht',he⟩ := agree a
    refine ⟨_,⟨_,reach_mem (f n) ρ a,rfl⟩,t,ht',?_⟩
    rw [one_mul,mul_one]; exact he
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨a,rfl⟩ := (mem_arithmetic _ _).mp hu
    obtain ⟨t,ht',he⟩ := agree a
    refine ⟨_,reach_mem (f n) τ a,t,ht',?_⟩
    rw [one_mul,mul_one]; exact he

theorem untwisted_dual_cert (ho : FullOrbitBound) [Arena.Facts]
    (Y : Screen W I) (hY : FullComparisonData Y)
    (ρ : W.Anchor →* GL I ℤ_[2]) (ht : UnitTwist Y.ρ ρ) (h : Trail c k γ α) :
    MatrixCert atTop k.k (fun n => dualGroup (fieldRep (pullbackRepHom (c n).pass ρ)).range) := by
  have hc : MatrixCert atTop k.k (fun n => dualGroup (arithmetic ρ (c n).pass)) :=
    (orbit_coarse ho Y hY h).linked _ (fun _ => dual_integral (integral_arithmetic _ _))
      (dual_twist_link ht (fun n => (c n).Z) (fun n => (c n).pass))
  simpa only [arithmetic_eq,reachHom,fieldRep] using hc

end AbsoluteHodge.Bridge
