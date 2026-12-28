module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Countability
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Split

/-!
# Weight ∩ Hodge loci
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate GaussManin RSys Module
open Topology MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {F : Family qbar d} {n : Type} [DecidableEq n] [Fintype n]
variable {op : AddMonoid.End F.DR} {e : F.Frame n} {a w : ℤ} {ρ : F.R →+* ℂ} {A : Sky n}

abbrev glow (A : Sky n) (w p : ℤ) :=
  weight A w ⊓ filtration A p

lemma conj_W (h : A.IsMHS id) (w) :
    conjSub (A.W id w) = A.W id w := by
  obtain ⟨M,hM⟩ := h
  rw [hM.W_eq, M.conjSub_W]

abbrev dim {n : Type} (V : Sub n) := finrank ℂ V

-- cf Surface/Variation/Patch
omit [DecidableEq n] in
lemma dim_conj (W : Sub n) : finrank ℂ (conjSub W) = finrank ℂ W := by
  let e : (n → ℂ) ≃ₗ[ℝ] (n → ℂ) := starLinearEquiv ℝ
  let e' : conjSub W ≃ₗ[ℝ] W := e.ofSubmodule' (W.restrictScalars ℝ)
  have := e'.finrank_eq
  rw [← finrank_mul_finrank ℝ ℂ, ← finrank_mul_finrank ℝ ℂ W, Complex.finrank_real_complex] at this
  omega

lemma balance (h : A.IsMHS id) (w p q) (e : p + q = w + 1) :
    dim (glow A w p) + dim (glow A w q) + dim (weight A (w-1)) =
      dim (glow A (w-1) p) + dim (glow A (w-1) q) + dim (weight A w) := by
  let V := A.W id (w-1)
  let U := A.W id w
  let X := A.F id p
  let Y := conjSub (A.F id q)
  have le : V ≤ U := h.opposed.monoW (by omega)
  have eq : (V ⊔ (U ⊓ X)) ⊔ (V ⊔ (U ⊓ Y)) = U := by
    rw [← sup_assoc, sup_eq_left.mpr (le_sup_left (a := V) (b := U ⊓ X))]
    exact le_antisymm (sup_le (sup_le le inf_le_left) inf_le_left) (h.opposed.spanning _ _ _ e)
  have meet : (V ⊔ (U ⊓ X)) ⊓ (V ⊔ (U ⊓ Y)) = V :=
    le_antisymm (h.opposed.disjoint _ _ _ e) (le_inf le_sup_left le_sup_left)
  have d₀ := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ (U ⊓ X)) (V ⊔ (U ⊓ Y))
  rw [eq,meet] at d₀
  have dx := Submodule.finrank_sup_add_finrank_inf_eq V (U ⊓ X)
  have dy := Submodule.finrank_sup_add_finrank_inf_eq V (U ⊓ Y)
  rw [← inf_assoc, inf_of_le_left le] at dx dy
  have cy (u) : finrank ℂ ↥(A.W id u ⊓ A.F id q) = finrank ℂ ↥(A.W id u ⊓ Y) := by
    rw [← dim_conj, map_inf, conj_W h]
  simp only [glow, weight, filtration, ← map_inf (glSub A.P)]
  simp only [dim, finrank_glSub]
  rw [cy w, cy (w-1)]
  linarith only [d₀,dx,dy]

/-- If the dimensions of weight steps don't change and
glow dimensions can only go up, in fact they don't change. -/
lemma steady {B : Sky n} (h : A.IsMHS id) (g : B.IsMHS id)
    (wt : ∀ w, dim (weight A w) = dim (weight B w))
    (le : ∀ w p, dim (glow A w p) ≤ dim (glow B w p))
    (w : ℤ) :
    ∀ p, dim (glow A w p) = dim (glow B w p) := by
  obtain ⟨l,bot⟩ := g.opposed.botW
  obtain ⟨b,bw,bl⟩ : ∃ b : ℤ, b ≤ w ∧ b ≤ l := ⟨_, min_le_left .., min_le_right ..⟩
  induction w, bw using Int.leInduction with
  | base =>
    intro p
    apply le_antisymm (le _ _)
    have eq := bot_unique ((g.opposed.monoW bl).trans bot.le)
    rw [glow, weight, eq, map_bot, bot_inf_eq]
    simp [dim]
  | succ v _ ih =>
    intro p
    let q := v+1+1-p
    have e : p + q = (v+1)+1 := by unfold q; omega
    have da := balance h (v+1) p q e
    have db := balance g (v+1) p q e
    rw [add_sub_cancel_right] at da db
    rw [wt,wt,ih,ih] at da
    have := le (v+1) p
    have := le (v+1) q
    omega

variable [ArchTateTheory] [HodgePolar] [Marked.GenericSources] [Spread.BasicFacts.{0}]

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
