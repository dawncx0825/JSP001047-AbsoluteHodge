module
public import OAI.NumberTheory.Transcendence.Geo.Proj.General

/-! Varying one row of a general system while retaining an arbitrary
open condition on the entire matrix of coefficients. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.Disk.Layers
open AlgebraicGeometry Filter MvPolynomial

variable {ι K : Type} {η : ι → Type} [DecidableEq ι]
    (c : (Σ i, η i) → K) (i : ι)

def restore (a : η i → K) : (Σ j, η j) → K :=
  fun ⟨j,t⟩ => if h : j = i then a (h ▸ t) else c ⟨j,t⟩

theorem restore_row (a : η i → K) (t : η i) :
    restore c i a ⟨i,t⟩ = a t := by simp [restore]

theorem restore_other (a : η i → K) {j : ι} (e : j ≠ i) (t : η j) :
    restore c i a ⟨j,t⟩ = c ⟨j,t⟩ := by simp [restore,e]

theorem retain [Field K] (p : MvPolynomial (Σ i, η i) K) (hp : eval c p ≠ 0) :
    ∀ᶠ a in generalCoefficients (η i) K, eval (restore c i a) p ≠ 0 := by
  let u : (Σ j, η j) → MvPolynomial (η i) K := fun ⟨j,t⟩ =>
    if h : j = i then X (h ▸ t) else C (c ⟨j,t⟩)
  have e (a) : eval (restore c i a) p = eval a (bind₁ u p) := by
    have eq : eval (restore c i a) = (eval a).comp (bind₁ u).toRingHom := by
      apply ringHom_ext
      · intro k
        simp
      · rintro ⟨j,t⟩
        by_cases hj : j = i
        · subst j
          simp [u,restore]
        · simp [u,restore,hj]
    exact RingHom.congr_fun eq p
  have ne : bind₁ u p ≠ 0 := by
    have r : restore c i (fun t => c ⟨i,t⟩) = c := by
      funext ⟨j,t⟩
      by_cases hj : j = i
      · subst j; exact restore_row ..
      · exact restore_other _ _ _ hj _
    intro z
    apply hp
    exact (congrArg (fun a => eval a p) r.symm).trans ((e _).trans (by rw [z,map_zero]))
  exact (eventually_eval_ne_zero ne).mono fun a ha => (e a).trans_ne ha

end AbsoluteHodge.Bridge.Disk.Layers
