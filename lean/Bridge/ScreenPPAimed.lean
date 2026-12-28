module
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GraphFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TerminalShears
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.MovingCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts

/-! An integral shear preserving the weighted flags fixes the paired state.
Restricting its action to any band yields the contravariant arrow law. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Matrix Filter LimitStates FlagInterpolation FullBand DigitWindows

variable {Ω I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Digit] {B : Batch Ω} {t : Therm} {K : LogScale B.U} {N : ℕ} {ξ : Splits} {C : ℝ}

section
omit [Digit] [Fintype I] [Fintype J] in
lemma link_germ (u : Ultrafilter Ω) {R : Type} [Semiring R] (f : Ω → Matrix J I R) :
    matrixGerm u (fun i => link (f i)) = link (matrixGerm u f) := by
  ext (x|x) (y|y)
  · exact congrArg (· x y) (matrixGerm_one (I := I) (A := R) u)
  · rfl
  · rfl
  · exact congrArg (· x y) (matrixGerm_one (I := J) (A := R) u)

omit [Digit] in
lemma link_inv {R : Type} [CommRing R] (f : Matrix J I R) :
    (link f)⁻¹ = link (-f) := by
  apply inv_eq_left_inv
  rw [← link_add, neg_add_cancel]
  simp [link]

private lemma link_cost {w : I → ℤ} {v : J → ℤ} {F : Matrix J I (UltraGerm B.U ℂ)}
    (h : K.log.All .sub (turn K w v F)) :
    K.log.All .sub (turn K (Sum.elim w v) (Sum.elim w v) (link F)) := by
  have he : turn K (Sum.elim w v) (Sum.elim w v) (link F) =
      fromBlocks (turn K w w 1) (turn K v w 0) (turn K w v F) (turn K v v 1) := by
    ext (_|_) (_|_) <;>
      simp only [link, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, turn_apply, Sum.elim_inl, Sum.elim_inr]
  rw [he, turn_one, turn_zero, turn_one]
  exact all_blocks .sub_one .zero h .sub_one

omit [Digit] [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
private lemma real_germ (u : Ultrafilter Ω) (f : Ω → Matrix J I ℤ) :
    let g := matrixGerm u (fun i => (f i).map (Int.cast : ℤ → ℂ))
    g.map (germMap u (starRingEnd ℂ)) = g := by
  ext x y
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun i => ?_
  change star ((f i x y : ℤ) : ℂ) = _
  simp

end

variable [FullBand.Numeric] {L : Lamp B t}

lemma wire_link {X : Pack B.U I} {Y : Pack B.U J}
    (h : Lamp.Mobile K N ξ C L) (f : Ω → Matrix J I ℤ)
    (hx : X.Valid N) (hy : Y.Valid N) (hf : X.Arrow K Y (matrixGerm B.U f)) :
    ((L.state X).ctensor (L.state Y)).wire
      (fun i => (link (f i)).map Int.cast) = (L.state X).ctensor (L.state Y) := by
  rw [← h.pair hx hy]
  have he : matrixGerm B.U (fun i => (link (f i)).map (Int.cast : ℤ → ℂ)) =
      link ((matrixGerm B.U f).map (glow B.U)) := by
    change (matrixGerm B.U (fun i => link (f i))).map (glow B.U) = _
    rw [link_germ,link,fromBlocks_map,Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_zero _ (map_zero _),Matrix.map_one _ (map_zero _) (map_one _)]
  apply h.move _ (hx.pair hy) (hx.pair hy) _ (real_germ _ (fun i => link (f i)))
  · intro r
    rw [he]
    exact (Maps.one.fromBlocks .zero (hf.maps r) .one).push_eq (unit_link _)
  · rw [he]
    exact link_cost hf.turned
  · rw [he, link_inv]
    exact link_cost (by rw [turn_neg]; exact hf.turned.neg)
  · rw [he]
    exact unit_link _

section
omit [Digit] [FullBand.Numeric]

lemma link_det (f : Matrix J I ℤ) : IsUnit (dbl (link f)ᵀ).det :=
  (isUnit_iff_isUnit_det _).mp (dblGL ((isUnit_transpose _).mpr (unit_link f)).unit).isUnit

private lemma realify_link (f : Matrix J I ℤ) :
    realify ((link f).map (Int.cast : ℤ → ℂ))⁻¹ᵀ =
      (dbl (link (-f))ᵀ).map Int.cast := by
  have he : (link f).map (Int.cast : ℤ → ℂ) = link (f.map Int.cast) := by
    rw [link,fromBlocks_map,Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.map_zero _ Int.cast_zero,Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [he, link_inv]
  ext ⟨a, _ | _⟩ ⟨b, _ | _⟩ <;> cases a <;> cases b <;>
    simp [link,realify,dbl_apply,one_apply]
  all_goals split <;> simp
end

omit [FullBand.Numeric] in
lemma link_proj (R : Region) (f : Matrix J I ℤ) (y : Labels (R.all (J × Bool))) :
    (R.sumCLabels I J (R.aut (link_det f) ((R.sumCLabels I J).symm (0, y)))).1 =
      R.op (dbl fᵀ) y := by
  let z : (I ⊕ J) × Bool → Word R := (R.sumCLabels I J).symm (0,y)
  change (J × Bool → Word R) at y
  ext ⟨i,p⟩
  change (∑ k : (I ⊕ J) × Bool, ((dbl (link f)ᵀ ((.inl i), p) k : ℤ) : Word R) *
      z k) =
    ∑ k : J × Bool, ((dbl fᵀ (i,p) k : ℤ) : Word R) * (y k : Word R)
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hl (j : I) (q : Bool) : z (.inl j,q) = 0 := rfl
  have hr (j : J) (q : Bool) : z (.inr j,q) = y (j,q) := rfl
  simp [hl,hr,link,dbl_apply]

variable [StateSpace.ComplexFacts] [StateSpace.TensorFacts] [B.VanishingBatch]

lemma aimed_of_mobile (h : Lamp.Mobile K N ξ C L) : Lamp.Aimed K N L where
  map {I J} _ _ {X Y} H f hx hy hf := by
    classical
    have e := congrArg (fun x => FullBand.onBand x H) (wire_link h f hx hy hf)
    rw [wire_eq_label, label_eq_act,
      show (fun i => realify ((link (f i)).map (Int.cast : ℤ → ℂ))⁻¹ᵀ) =
        (fun i => (dbl (link (-(f i)))ᵀ).map Int.cast) from funext fun i => realify_link _,
      onBand_int _ _ _ (fun i => link_det (-(f i))), onBand_ctensor] at e
    let aut := fun i => (H i).aut (link_det (-(f i)))
    let sep := fun i => ((H i).sumCLabels I J).symm
    have q : B.QuasiAdditiveEquiv (fun i => (aut i).toEquiv) := .addEquiv aut
    have s : B.QuasiAdditiveEquiv (fun i => (sep i).toEquiv) := .addEquiv sep
    have hm := ((Obj.relabel_eq_iff q).mp e).1
    let a := L.obj H X
    let b := L.obj H Y
    have hh := (Obj.map_fst a b).comp ((Obj.map_relabel_symm s (a.pack b)).comp
      (hm.comp ((Obj.map_relabel s (a.pack b)).comp (Obj.map_inr a b))))
    refine hh.neg.congr ?_
    intro i y
    change -((H i).sumCLabels I J (aut i (sep i (0,y)))).1 = (H i).op (dbl (f i)ᵀ) y
    rw [show ((H i).sumCLabels I J (aut i (sep i (0,y)))).1 = _ from link_proj _ _ _]
    change (J × Bool → Word (H i)) at y
    ext p
    change -(∑ k, ((dbl (-(f i))ᵀ p k : ℤ) : Word (H i)) * (y k : Word (H i))) =
      ∑ k, ((dbl (f i)ᵀ p k : ℤ) : Word (H i)) * (y k : Word (H i))
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ⟨_,_⟩ _ => by rcases p with ⟨_,_⟩; simp [dbl_apply]; split <;> simp

end AbsoluteHodge.Bridge.PP
