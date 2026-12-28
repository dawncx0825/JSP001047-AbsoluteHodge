module
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.FiniteRange
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import Mathlib.RingTheory.Unramified.LocalStructure

/-! Uniform height control under an étale map by expressing elements
locally as ratios of integral elements on a finite open cover. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.SeedRetention
open OAI.NumberTheory.Transcendence Arith
open PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds

section
variable {A B ι τ : Type} [CommRing A] [CommRing B] {g : ι → A}

private def Bound (g : ι → A) (x : A) : Prop :=
  ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (t : A →+* K),
    height (t x) ≤ C * (1 + affineHeight (t ∘ g))

private theorem tuple_bound [Fintype τ] (h : τ → A) (hh : ∀ j, Bound g (h j)) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (t : A →+* K),
      affineHeight (t ∘ h) ≤ C * (1 + affineHeight (t ∘ g)) := by
  unfold Bound at hh
  choose c hc using hh
  refine ⟨∑ i, c i,fun K _ _ t => ?_⟩
  rw [Finset.sum_mul]
  exact (affineHeight_le_sum _).trans (Finset.sum_le_sum fun i _ => hc i K t)

private theorem log_le {K : Type} [Field K] [CharZero K] (z : ι → K) :
    Real.log 2 ≤ Real.log 2 * (1 + affineHeight z) :=
  le_mul_of_one_le_right (Real.log_nonneg (by norm_num))
    (le_add_of_nonneg_right (affineHeight_nonneg _))

private theorem generated_bound [Fintype ι] {W : Hall} {g : ι → W.A} (hg : Generates W g)
    (x : W.A) : Bound g x := by
  have hx : x ∈ Algebra.adjoin W.E (Set.range g) := hg.symm ▸ (show x ∈ (⊤ : Subalgebra W.E W.A) from trivial)
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    refine ⟨1,fun K _ _ t => ?_⟩
    rw [one_mul]
    exact (height_le_affineHeight (Set.finite_range (t ∘ g)) i).trans
      (le_add_of_nonneg_left zero_le_one)
  | algebraMap r =>
    refine ⟨height r,fun K _ _ t => ?_⟩
    change height ((t.comp (algebraMap W.E W.A)) r) ≤ _
    rw [height_map]
    exact le_mul_of_one_le_right (height_nonneg _) (le_add_of_nonneg_right (affineHeight_nonneg _))
  | add x y _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    refine ⟨Real.log 2 + (c+d),fun K _ _ t => ?_⟩
    rw [map_add,add_mul,add_mul]
    exact (height_add_le _ _).trans (add_le_add (log_le _) (add_le_add (hc K t) (hd K t)))
  | mul x y _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    refine ⟨c+d,fun K _ _ t => ?_⟩
    rw [map_mul,add_mul]
    exact (height_mul_le _ _).trans (add_le_add (hc K t) (hd K t))

variable [Algebra A B]

open Polynomial in
private theorem integral_bound (h : ∀ x, Bound g x) {b : B} (hb : IsIntegral A b) :
    Bound (algebraMap A B ∘ g) b := by
  classical
  obtain ⟨p,hm,hp⟩ := hb
  let _ := p.finite_range_coeff.fintype
  let v : Set.range p.coeff → A := Subtype.val
  obtain ⟨c,hc⟩ := tuple_bound v (fun i => h (v i))
  refine ⟨Real.log 2 + c,fun K _ _ t => ?_⟩
  let a := t.comp (algebraMap A B)
  have hr : (p.map a).IsRoot (t b) := by
    rw [IsRoot.def,eval_map]
    change eval₂ (t.comp (algebraMap A B)) (t b) p = 0
    rw [← eval₂_map,eval₂_at_apply,eval_map,hp,map_zero]
  have hh : affineHeight (p.map a).coeff ≤ affineHeight (a ∘ v) := by
    apply affineHeight_mono (Set.finite_range _)
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨p.coeff i,i,rfl⟩,(coeff_map a i).symm⟩
  rw [add_mul]
  exact (height_root_le (hm.map a).ne_zero hr).trans
    (add_le_add (log_le _) ((projectiveHeight_le_affineHeight _).trans (hh.trans (hc K a))))

private theorem quasifinite_bound [Algebra.FiniteType A B] [Algebra.QuasiFinite A B]
    (h : ∀ x, Bound g x) (b : B) : Bound (algebraMap A B ∘ g) b := by
  obtain ⟨s,hs,hcover⟩ := integral_ratios A b
  have hd (d : s) : Bound (algebraMap A B ∘ g) (d : B) := integral_bound h (hs _ d.2).1
  have hn (d : s) : Bound (algebraMap A B ∘ g) ((d : B) * b) := integral_bound h (hs _ d.2).2
  unfold Bound at hd hn
  choose c hc using hd
  choose r hr using hn
  obtain ⟨C,hC⟩ := (Set.finite_range (fun d : s => r d + c d)).bddAbove
  refine ⟨C,fun K _ _ t => ?_⟩
  obtain ⟨d,hd',hne⟩ := hcover K t
  let j : s := ⟨d,hd'⟩
  have he : t (d * b) / t d = t b := (div_eq_iff hne).mpr (by rw [map_mul,mul_comm])
  have hi : r j + c j ≤ C := hC ⟨j,rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (add_nonneg zero_le_one (affineHeight_nonneg _)))
  rw [← he,add_mul]
  exact (height_div_le _ _).trans (add_le_add (hr j K t) (hc j K t))

end

theorem upper_height : UpperHeight := by
  intro H W w hw ι _ g hg τ _ h
  let _ := w.ψ.toAlgebra
  have _ : Algebra.Etale W.A H.A := hw.toAlgebra
  obtain ⟨c,hc⟩ := tuple_bound h (fun i => quasifinite_bound (generated_bound hg) (h i))
  refine ⟨1+c,fun K _ _ t => ?_⟩
  rw [add_mul,one_mul]
  exact add_le_add (le_add_of_nonneg_right (affineHeight_nonneg _)) (hc K t)

end AbsoluteHodge.Bridge.SeedRetention
