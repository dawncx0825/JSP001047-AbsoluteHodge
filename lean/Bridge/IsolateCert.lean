module
public import Bridge.IsolateCertTail
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Certificates

/-! Apply the upstream vector certificate at the actual integral mark.
The column action can be the action on the dual representation. The
normalization of the leading coordinate is used only when fixing vectors. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Isolate
open Matrix Module Filter Topology OAI.NumberTheory.Transcendence
open MumfordTate.Spec PeriodBounds.ArithmeticOrbits
variable {n : Type} {v : n → ℤ} {k : ℕ → ℝ}

/-- Separate the distinguished coordinate. -/
def splitMark (K : Type) [Field K] :
    (Option n → K) ≃ₗ[K] K × (n → K) :=
  LinearEquiv.piOptionEquivProd K (M := fun _ : Option n => K)

def certSpace (X : Set (Option n → ℚ_[2])) : Space n :=
  (Submodule.span ℚ_[2] X).map (splitMark ℚ_[2]).toLinearMap

theorem cert_rational (S : Submodule ℚ (Option n → ℚ)) :
    rationallyGenerated ((dyad S).map (splitMark ℚ_[2]).toLinearMap) := by
  refine ⟨(splitMark ℚ) '' (S : Set (Option n → ℚ)),?_⟩
  rw [dyad,Submodule.map_span,Set.image_image,Set.image_image]
  rfl

variable [Fintype n]

theorem bounty_rational {X : ℕ → Set (Option n → ℚ_[2])}
    (h : Bounty atTop k X) :
    ∀ᶠ i in atTop, rationallyGenerated (certSpace (X i)) := by
  obtain ⟨S,_,hs⟩ := h.rational
  filter_upwards [hs] with i hi
  unfold certSpace
  rw [← hi]
  exact cert_rational _

variable [DecidableEq n] {B : Pairing (Option n)} {G : Filtration (Option n)}
  {Γ : ℕ → Subgroup (GL (Option n) ℚ_[2])}

/-- Integrally mark the chosen vector before invoking MatrixCert.vec. -/
def mark (v : n → ℤ) : Option n → ℤ
  | none => 1
  | some i => v i

omit [Fintype n] [DecidableEq n] in
theorem coords_mark (v : n → ℤ) : (fun i => (mark v i : ℚ_[2])) = coords ℚ_[2] v := by
  funext i
  cases i <;> simp [coords,mark]

theorem marked_bounty (hk : Tendsto k atTop atTop) (h : MatrixCert atTop k Γ) (v : n → ℤ) :
    Bounty atTop k (fun i => integralVectorOrbit (Γ i) (mark v)) :=
  h.vec (fun _ => mark v) fun _i _ hε =>
    ((tendsto_rpow_atTop hε).comp hk).eventually (eventually_ge_atTop _)

/-- The arithmetic orbit of the column (1,v) in the supplied group. -/
def orbitSpace (Γ : Subgroup (GL (Option n) ℚ_[2])) (v : n → ℤ) : Space n :=
  certSpace (integralVectorOrbit Γ (mark v))

theorem orbit_mem {Γ : Subgroup (GL (Option n) ℚ_[2])} {g : GL (Option n) ℚ_[2]}
    (hg : g ∈ Γ) (v : n → ℤ) :
    splitMark ℚ_[2] (g.val *ᵥ coords ℚ_[2] v) ∈ orbitSpace Γ v := by
  refine ⟨_,Submodule.subset_span ⟨g,hg,?_⟩,rfl⟩
  rw [coords_mark]

theorem orbit_mark (Γ : Subgroup (GL (Option n) ℚ_[2])) (v : n → ℤ) :
    markedRow v ∈ orbitSpace Γ v := by
  have h := orbit_mem Γ.one_mem v
  rw [Units.val_one,one_mulVec] at h
  exact h

/-- Nontrivial ranks alone need a single simultaneous packet comparison. -/
def OrbitSelection (B : Pairing (Option n)) (G : Filtration (Option n)) (v : n → ℤ)
    (Γ : ℕ → Subgroup (GL (Option n) ℚ_[2])) : Prop :=
  BadRanks B G v (fun i => integralSlice (orbitSpace (Γ i) v))

theorem fixed_from_bounty (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (h : Bounty atTop k (fun i => integralVectorOrbit (Γ i) (mark v)))
    (select : OrbitSelection B G v Γ) :
    ∀ᶠ i in atTop, ∀ x, splitMark ℚ_[2] x ∈ orbitSpace (Γ i) v →
      x none = 1 → x = coords ℚ_[2] v := by
  have ht := dyadic_tail_fixed hg h1 (fun i => orbitSpace (Γ i) v)
    (Eventually.of_forall (fun i => orbit_mark (Γ i) v)) (bounty_rational h) select
  filter_upwards [ht] with i hi
  intro x hx he
  exact (splitMark ℚ_[2]).injective (hi _ hx he)

theorem fixed_from_cert (hg : B.Pure G) (h1 : G 1 ≤ LinearMap.ker (rowFunctional v))
    (hk : Tendsto k atTop atTop) (h : MatrixCert atTop k Γ)
    (select : OrbitSelection B G v Γ)
    (h0 : ∀ᶠ i in atTop, ∀ g ∈ Γ i, (g.val *ᵥ coords ℚ_[2] v) none = 1) :
    ∀ᶠ i in atTop, ∀ g ∈ Γ i, g.val *ᵥ coords ℚ_[2] v = coords ℚ_[2] v := by
  filter_upwards [fixed_from_bounty hg h1 (marked_bounty hk h v) select,h0] with i hi hnorm
  exact fun g hmem => hi _ (orbit_mem hmem v) (hnorm g hmem)

end AbsoluteHodge.Isolate
