module
public import Bridge.ScreenPPUnion
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Products

/-! The two simultaneous readings provide their direct sum through the fixed permutation of the doubled wire labels. -/
@[expose] public noncomputable section
namespace AbsoluteHodge.Bridge.PP
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.MovingFlags
open HodgeBounds SchwarzBounds DigitWindows LimitStates Filter Matrix FlagInterpolation
open scoped Alphabet
variable [Digit] {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {Γ : Type*}

local notation "Zp" => ℤ_[Digit.val]

omit [DecidableEq m] [DecidableEq n] in
private lemma entry (R : Region) (A : Matrix m m Zp) (v : CTag m R) (i : m) (b : Bool) :
    copP R A v (i,b) = ∑ l, PadicInt.toZModPow R.len (A i l) * v (l,b) := by
  simp [copP_eq,cop,op_apply,dbl_apply,mulVec,dotProduct,Fintype.sum_prod_type,dropP,ite_mul]

private lemma swap_pair (R : Region)
    {x : GL m Zp} {y : GL n Zp} {z : GL (m ⊕ n) Zp}
    (h : z.val = fromBlocks x.val 0 0 y.val) :
    ((R.sumCLabels m n).symm.toAddMonoidHom.comp
      ((relay R x).toAddMonoidHom.prodMap (relay R y).toAddMonoidHom)) =
    (relay R z).toAddMonoidHom.comp (R.sumCLabels m n).symm.toAddMonoidHom := by
  rw [relay_forward,relay_forward,relay_forward,h]
  apply AddMonoidHom.ext
  rintro ⟨u,v⟩
  let w₀ : CTag (m ⊕ n) R := (R.sumCLabels m n).symm (u,v)
  funext w
  rcases w with ⟨i|j,b⟩
  · change copP R x.valᵀ u (i,b) =
      copP R (fromBlocks x.val 0 0 y.val)ᵀ w₀ (.inl i,b)
    erw [entry,entry,Fintype.sum_sum_type]
    simp only [transpose_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.zero_apply,
      map_zero,zero_mul,Finset.sum_const_zero,add_zero]
    rfl
  · change copP R y.valᵀ v (j,b) =
      copP R (fromBlocks x.val 0 0 y.val)ᵀ w₀ (.inr j,b)
    erw [entry,entry,Fintype.sum_sum_type]
    simp only [transpose_apply,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,
      map_zero,zero_mul,Finset.sum_const_zero,zero_add]
    rfl

variable [FullBand.Core] [StateSpace.TensorFacts] {T : Γ → Tint S k N}
    {P : Palette fun g => (T g).C} {x : Γ → Score S m} {y : Γ → Score S n}
    {z : Γ → Score S (m ⊕ n)}

set_option maxHeartbeats 600000 in
lemma Reads.pair (hx : Reads T P x) (hy : Reads T P y)
    (vx : ∀ g, (x g).pack.Valid N) (vy : ∀ g, (y g).pack.Valid N)
    (hz : ∀ g, (z g).pack = (x g).pack.pair (y g).pack)
    (e : ∀ g i, ((z g).g i).val = fromBlocks ((x g).g i).val 0 0 ((y g).g i).val) :
    Reads T P z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨max a b,?_⟩
  intro R _ v hv box
  obtain ⟨hl,hr⟩ := max_le_iff.mp hv
  let f (i) : CTag m (R i) × CTag n (R i) ≃+ CTag (m ⊕ n) (R i) := ((R i).sumCLabels m n).symm
  apply (((ha R hl box).pack (hb R hr box)).run f).congr
  intro g
  let t := T g
  have obj : t.obj R (z g).pack = t.C.run f (t.C.pack (t.obj R (x g).pack) (t.obj R (y g).pack)) := by
    apply Subtype.ext
    change (t.L.state (z g).pack).onBand R = _
    rw [hz,t.lights.pair (vx g) (vy g),FullBand.onBand_ctensor]
    rfl
  change t.C.run f (t.C.pack (t.reading (x g) R) (t.reading (y g) R)) = t.reading (z g) R
  simp only [Tint.reading,obj,LabelOperators.run_eq_forward]
  erw [← t.C.forward_pack,← t.C.forward_comp,← t.C.forward_comp]
  congr 1
  exact funext fun i => swap_pair (R i) (e g i)

end AbsoluteHodge.Bridge.PP
