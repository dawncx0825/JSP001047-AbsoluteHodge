module
public import Bridge.K1Shift
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof

/-! Intermediate changes of frame cancel along an excursion, along
its reverse, and in the ordered product of all excursions. The final
doubling then respects the same change on both copies. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.K1
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open Matrix Equiv AnnularComparison
open scoped Alphabet

private lemma inter_play {M : Type} [Monoid M] {n : ℕ}
    (s s' : EvaluationDiagram M n) (p : Fin (n+1) → M) (r : Bool)
    (up : ∀ i, s'.up i * p i.castSucc = p i.succ * s.up i)
    (dn : ∀ i, s'.down i * p i.succ = p i.castSucc * s.down i)
    (hit : s'.hit r * p (Fin.last _) = p (Fin.last _) * s.hit r) :
    s'.play r * p 0 = p 0 * s.play r := by
  apply s'.play_induct r (fun i x => x * p i = p i * s.part r i)
  · rw [hit,s.part_last]
  · intro i x ih
    rw [s.part_castSucc, mul_assoc,up,← mul_assoc, mul_assoc (s'.down i),
      ih, ← mul_assoc, dn]
    simp only [mul_assoc]

private lemma inter_tune {M W : Type} [Monoid M] [Fintype W] {len : W → ℕ}
    (o : FullOrder W) (s s' : ∀ w, EvaluationDiagram M (len w)) (p : M) (r : Bool)
    (songs : ∀ w, (s' w).play r * p = p * (s w).play r) :
    tune o s' r * p = p * tune o s r := by
  unfold tune
  induction march o r with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [mul_assoc,ih,← mul_assoc,songs,mul_assoc]

section
variable {R X Y : Type} [CommRing R] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]
local notation "Op" => Matrix (X × Y) (X × Y) R

private lemma inter_stack (σ : Perm X) {A B C D A' B' C' D' : Op}
    (a : A' * (σ.prodCongr (Equiv.refl Y)).pmat R = (σ.prodCongr (Equiv.refl Y)).pmat R * A)
    (b : B' * (σ.prodCongr (Equiv.refl Y)).pmat R = (σ.prodCongr (Equiv.refl Y)).pmat R * B)
    (c : C' * (σ.prodCongr (Equiv.refl Y)).pmat R = (σ.prodCongr (Equiv.refl Y)).pmat R * C)
    (d : D' * (σ.prodCongr (Equiv.refl Y)).pmat R = (σ.prodCongr (Equiv.refl Y)).pmat R * D) :
    stack A' B' C' D' * (σ.prodCongr (Equiv.refl (Bool × Y))).pmat R =
      (σ.prodCongr (Equiv.refl (Bool × Y))).pmat R * stack A B C D := by
  rw [mul_pmat,pmat_mul] at a b c d ⊢
  ext ⟨i,(_|_),x⟩ ⟨j,(_|_),y⟩
  · exact congrFun (congrFun a (i,x)) (j,y)
  · exact congrFun (congrFun b (i,x)) (j,y)
  · exact congrFun (congrFun c (i,x)) (j,y)
  · exact congrFun (congrFun d (i,x)) (j,y)

private lemma inter_double (σ : Perm X) {A B A' B' : Op}
    (a : A' * (σ.prodCongr (Equiv.refl Y)).pmat R = (σ.prodCongr (Equiv.refl Y)).pmat R * A)
    (b : B' * (σ.prodCongr (Equiv.refl Y)).pmat R = (σ.prodCongr (Equiv.refl Y)).pmat R * B) :
    (double A' B').val * (σ.prodCongr (Equiv.refl (Bool × Y))).pmat R =
      (σ.prodCongr (Equiv.refl (Bool × Y))).pmat R * (double A B).val := by
  rw [double_eq,double_eq]
  apply inter_stack
  · rw [sub_mul,mul_sub,add_mul,mul_add,a,mul_assoc,a,← mul_assoc,mul_assoc A',b,
      ← mul_assoc,a]
    simp only [mul_assoc]
  · rw [sub_mul,mul_sub,one_mul,mul_one,mul_assoc,b,← mul_assoc,a,mul_assoc]
  · rw [sub_mul,mul_sub,one_mul,mul_one,mul_assoc,a,← mul_assoc,b,mul_assoc]
  · exact b
end

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {B : TestBlocks V} {L : WindingLayout B a} {g : RouteSelection V}
    {R : Type} [CommRing R] {ι : Type}

lemma shift_loop {s s' : L.Score g R} {k : L.Kits} {vary : Bool}
    {β : ∀ j, L.Gauge j} (c : Perm L.C)
    (C : ℕ) (l : ι → ℕ) (v : ι) (d : ℕ)
    (ready : L.Ready k vary) (align : WindingLayout.Score.Match vary s s' β) (r : Bool) :
    s'.loop k vary C l v d r * (stripFrame (L := L) β c l v d).pmat R =
      (stripFrame (L := L) β c l v d).pmat R * s.loop k vary C l v d r := by
  apply inter_tune
  rintro ⟨j,i⟩
  obtain ⟨A,points,start,col⟩ := align.2.2 j i
  let f := fun x => (stripFrame (L := L) (Function.update β j (L.red j (A x))) c l v d).pmat R
  have h0 : f 0 = (stripFrame (L := L) β c l v d).pmat R := by
    unfold f
    rw [start,Function.update_eq_self]
  rw [← h0]
  apply inter_play _ _ f
  · exact fun x => shift_step c C l v d ready align j i A points x.castSucc x.succ
  · exact fun x => shift_step c C l v d ready align j i A points x.succ x.castSucc
  · exact shift_pulse β c l v d j i r _ col

theorem telescope (L : WindingLayout B a) : L.Telescope := by
  intro g R _ s s' k vary β c C ι l v d ready align P
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Units.ext
  let σ := L.repeatBoth l v (L.joint (L.relabelBy β c))
  exact inter_double σ (shift_loop c C l v d ready align false)
    (shift_loop c C l v d ready align true)

end AbsoluteHodge.Bridge.K1

