module
public import Bridge.IsolateCert

/-! Row fixation from a column certificate. Taking the dual sends g to
the transpose of its inverse. The subgroup generated this way contains
the transpose of every element, so the result is for right multiplication
by the original group. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Filter Topology OAI.NumberTheory.Transcendence
open MumfordTate.Spec PeriodBounds.ArithmeticOrbits
variable {n : Type} [Fintype n] [DecidableEq n]

def contragredient (n : Type) [Fintype n] [DecidableEq n] : GL n ℚ_[2] →* GL n ℚ_[2] where
  toFun g :=
    { val := (g⁻¹).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,transpose_one]
      inv_val := by rw [← Matrix.transpose_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,transpose_one] }
  map_one' := by ext i j; simp [one_apply,eq_comm]
  map_mul' g h := by
    apply Units.ext
    change ((g*h)⁻¹).valᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
    rw [_root_.mul_inv_rev,Units.val_mul,Matrix.transpose_mul]

def dualGroup (Γ : Subgroup (GL n ℚ_[2])) := Γ.map (contragredient n)

theorem dual_integral {Γ : Subgroup (GL n ℚ_[2])} (h : Integral Γ) :
    Integral (dualGroup Γ) := by
  rintro _ ⟨g,hg,rfl⟩ i j
  exact h (g⁻¹) (Γ.inv_mem hg) j i

theorem dual_linked (Γ : ℕ → Subgroup (GL n ℚ_[2])) :
    Linked atTop true Γ (dualGroup ∘ Γ) := by
  refine ⟨1,1,mul_one _,mul_one _,?_⟩
  apply Eventually.of_forall
  intro i
  have he (g : GL n ℚ_[2]) :
      (1 : Matrix n n ℚ).map (algebraMap ℚ ℚ_[2]) * (contragredient n g).val =
      (1 : ℚ_[2]) • ((g⁻¹).valᵀ * (1 : Matrix n n ℚ).map (algebraMap ℚ ℚ_[2])) := by
    rw [Matrix.map_one _ (by simp) (by simp),one_mul,mul_one,one_smul]
    rfl
  constructor
  · exact fun g hg => ⟨_,⟨g,hg,rfl⟩,1,norm_one,he g⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact ⟨g,hg,1,norm_one,he g⟩

variable {v : n → ℤ} {k : ℕ → ℝ} {Γ : ℕ → Subgroup (GL (Option n) ℚ_[2])}
  {B : Pairing (Option n)} {G : Filtration (Option n)}

/-- The original representation preserves the trivial summand. -/
def PreservesUnit (Γ : Subgroup (GL (Option n) ℚ_[2])) : Prop :=
  ∀ g ∈ Γ, g.val *ᵥ Pi.single none 1 = Pi.single none 1

theorem normalized_dual {Γ : Subgroup (GL (Option n) ℚ_[2])} (h : PreservesUnit Γ)
    (v : n → ℤ) :
    ∀ g ∈ dualGroup Γ, (g.val *ᵥ coords ℚ_[2] v) none = 1 := by
  rintro _ ⟨g,hg,rfl⟩
  have he := h (g⁻¹) (Γ.inv_mem hg)
  rw [mulVec_single_one] at he
  change ((g⁻¹).val.col none) ⬝ᵥ coords ℚ_[2] v = 1
  rw [he,single_dotProduct,one_mul]
  rfl

theorem fixed_rows_from_cert (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (hk : Tendsto k atTop atTop) (h : MatrixCert atTop k (dualGroup ∘ Γ))
    (select : OrbitSelection B G v (dualGroup ∘ Γ))
    (h0 : ∀ᶠ i in atTop, PreservesUnit (Γ i)) :
    ∀ᶠ i in atTop, ∀ g ∈ Γ i, coords ℚ_[2] v ᵥ* g.val = coords ℚ_[2] v := by
  filter_upwards [fixed_from_cert hg h1 hk h select
    (h0.mono fun _ hh => normalized_dual hh v)] with i hi
  intro g hmem
  have he := hi _ ⟨g⁻¹,(Γ i).inv_mem hmem,rfl⟩
  change ((g⁻¹)⁻¹).valᵀ *ᵥ coords ℚ_[2] v = coords ℚ_[2] v at he
  rw [inv_inv] at he
  exact (show coords ℚ_[2] v ᵥ* g.val = g.valᵀ *ᵥ coords ℚ_[2] v from
    funext fun j => dotProduct_comm (coords ℚ_[2] v) (g.val.col j)).trans he

/-- Instantiate the linked field of the upstream LinkedOrbitBounds. -/
theorem fixed_rows_from_linked (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (hk : Tendsto k atTop atTop) (hint : ∀ i, Integral (Γ i))
    (linked : ∀ U : ℕ → Subgroup (GL (Option n) ℚ_[2]), (∀ i, Integral (U i)) →
      Linked atTop true Γ U → MatrixCert atTop k U)
    (select : OrbitSelection B G v (dualGroup ∘ Γ))
    (h0 : ∀ᶠ i in atTop, PreservesUnit (Γ i)) :
    ∀ᶠ i in atTop, ∀ g ∈ Γ i, coords ℚ_[2] v ᵥ* g.val = coords ℚ_[2] v :=
  fixed_rows_from_cert hg h1 hk (linked _ (fun i => dual_integral (hint i)) (dual_linked Γ))
    select h0

end AbsoluteHodge.Isolate
